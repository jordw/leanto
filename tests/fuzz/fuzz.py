"""Differential fuzzing against Lean, in every language (tests/fuzz/README.md).

Run through bin/fuzz (inside the dev container, from the repository root):

    bin/fuzz [--seed N] [--count N] [--lang ts,rs,...] [--time S] [--max-size S]
             [--kinds nat,str,...] [--case ID[,ID...]] [--no-shrink]

tests/fuzz/Gen.lean writes random cases and Lean's own output for each; every
language's driver (tests/<lang>/fuzz.*) runs the same inputs through its
generated code (tests/<lang>/gen, Fixtures.Fuzz) and runtime; this script
diffs, shrinks each failing case to the smallest size that still fails (the
same kind and case seed: `Gen.lean --case`), and prints the seed and a
one-line repro. Failures listed in tests/fuzz/expected.tsv (known open bugs,
with their audit ids) are reported but do not fail the run.
"""

from __future__ import annotations

import argparse
import json
import os
import queue
import random
import resource
import signal
import subprocess
import sys
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LANGS = ["ts", "rb", "py", "java", "go", "rs"]
# A driver that produces no result for this long is stuck on its current case
# (every driver prints and flushes one line per case, in order): it is killed,
# the case is reported as a hang (language, case id, seed, repro) and fails
# the run, and the driver starts again on the rest. --case-timeout changes it.
CASE_TIMEOUT = 30.0
# Gen.lean and the drivers' builds (javac, go build, cargo build)
STEP_TIMEOUT = 900


def log(msg: str) -> None:
    print(msg, flush=True)


# --- Lean: cases and expected outputs ---

def gen_cases(out: Path, args: list[str]) -> list[dict]:
    """Runs Gen.lean (from the dev package, where Fixtures is built)."""
    with open(out, "w", encoding="utf-8") as f:
        try:
            r = subprocess.run(["lake", "env", "lean", "--run", str(ROOT / "tests/fuzz/Gen.lean"), *args],
                               cwd=ROOT / "dev", stdout=f, stderr=subprocess.PIPE, text=True,
                               timeout=STEP_TIMEOUT)
        except subprocess.TimeoutExpired:
            raise SystemExit(f"fuzz: Gen.lean {' '.join(args)} took more than {STEP_TIMEOUT} s: stopped")
    if r.returncode != 0:
        # Lean's own panics (from `!` accessors the probes use on purpose) go to
        # stderr too: show only the end
        sys.stderr.write(out.read_text(encoding="utf-8")[:4000] + r.stderr[-4000:])
        raise SystemExit(f"fuzz: Gen.lean failed (exit {r.returncode})")
    return [json.loads(line) for line in out.read_text(encoding="utf-8").split("\n") if line]


# --- the drivers ---

def run_step(what: str, cmd: list[str], **kw) -> None:
    """A build step, which must end within STEP_TIMEOUT."""
    try:
        subprocess.run(cmd, check=True, timeout=STEP_TIMEOUT, **kw)
    except subprocess.TimeoutExpired:
        raise SystemExit(f"fuzz: {what} took more than {STEP_TIMEOUT} s: stopped")


def build(langs: list[str], work: Path, java_classes: str | None) -> dict[str, list[str]]:
    """Builds what needs building; returns each language's driver command."""
    cmds: dict[str, list[str]] = {}
    for lang in langs:
        if lang == "ts":
            cmds[lang] = ["node", str(ROOT / "tests/ts/fuzz.ts")]
        elif lang == "rb":
            cmds[lang] = ["ruby", str(ROOT / "tests/rb/fuzz.rb")]
        elif lang == "py":
            cmds[lang] = ["python", str(ROOT / "tests/py/fuzz.py")]
        elif lang == "java":
            classes = str(Path(java_classes).resolve()) if java_classes else None
            if classes is None:
                classes = str(work / "jout")
                srcs = sorted(str(p) for p in (ROOT / "tests/java/gen").rglob("*.java"))
                log("== fuzz: javac")
                run_step("javac", ["javac", "--release", "25", "-encoding", "UTF-8", "-nowarn", "-d", classes,
                                   *srcs, str(ROOT / "tests/java/Fuzz.java")])
            else:
                run_step("javac", ["javac", "--release", "25", "-encoding", "UTF-8", "-cp", classes, "-d", classes,
                                   str(ROOT / "tests/java/Fuzz.java")])
            cmds[lang] = ["java", "-cp", classes, "Fuzz"]
        elif lang == "go":
            exe = str(work / "fuzz-go")
            log("== fuzz: go build")
            env = dict(os.environ, GOCACHE=str(ROOT / ".lake/go-cache"), GOFLAGS="-mod=mod")
            run_step("go build", ["go", "build", "-o", exe, "./fuzz"], cwd=ROOT / "tests/go", env=env)
            cmds[lang] = [exe]
        elif lang == "rs":
            log("== fuzz: cargo build")
            target = ROOT / ".lake/rs-target"
            env = dict(os.environ, CARGO_TARGET_DIR=str(target))
            run_step("cargo build", ["cargo", "build", "-q", "--locked", "--profile", "test", "--bin", "fuzz"],
                     cwd=ROOT / "tests/rs", env=env)
            cmds[lang] = [str(target / "debug/fuzz")]
        else:
            raise SystemExit(f"fuzz: unknown language {lang} (one of {','.join(LANGS)})")
    return cmds


def no_core_dumps() -> None:
    """A driver aborted by a stack overflow must not leave a core file behind."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def watch(cmd: list[str], path: Path, work: Path, case_timeout: float) -> tuple[list[str], bytes, int, bool]:
    """Runs a driver on the cases in `path`; returns its result lines, its
    stderr, its exit code, and whether it was killed for producing no result
    line within `case_timeout` seconds."""
    err_path = path.with_suffix(".err")
    with open(err_path, "wb") as err:
        proc = subprocess.Popen([*cmd, str(path)], stdout=subprocess.PIPE, stderr=err, stdin=subprocess.DEVNULL,
                                cwd=work, preexec_fn=no_core_dumps, start_new_session=True)
        lines: queue.Queue[bytes | None] = queue.Queue()

        def read() -> None:
            assert proc.stdout is not None
            for line in proc.stdout:
                lines.put(line)
            lines.put(None)
        threading.Thread(target=read, daemon=True).start()
        out: list[str] = []
        hung = False
        while True:
            try:
                line = lines.get(timeout=case_timeout)
            except queue.Empty:
                hung = True
                try:
                    os.killpg(proc.pid, signal.SIGKILL)  # the driver and anything it started
                except ProcessLookupError:
                    pass
                break
            if line is None:
                break
            out.append(line.decode("utf-8", "replace"))
        code = proc.wait()
    return out, err_path.read_bytes(), code, hung


def run_driver(cmd: list[str], cases: list[dict], work: Path, lang: str,
               case_timeout: float = CASE_TIMEOUT, seed: int | None = None) -> dict[str, dict]:
    """Every case's result. A driver that dies (a stack overflow in Rust or Go
    aborts the process) is charged with the case it was running and started
    again on the rest; so is one that hangs (no result within case_timeout
    seconds), which is killed and its case reported as a hang."""
    results: dict[str, dict] = {}
    todo = cases
    while todo:
        path = work / f"in-{lang}.jsonl"
        path.write_text("".join(json.dumps({"id": c["id"], "probe": c["probe"], "input": c["input"]},
                                           ensure_ascii=False) + "\n" for c in todo), encoding="utf-8")
        out, err, code, hung = watch(cmd, path, work, case_timeout)
        got = 0
        for line in out:
            try:
                d = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(d, dict) and "id" in d:
                results[d["id"]] = d
                got += 1
        rest = [c for c in todo if c["id"] not in results]
        if not rest:
            break
        stuck = rest[0]["id"]
        if hung:
            log(f"   {lang}: HANG on case {stuck}" + (f" (seed {seed})" if seed is not None else "")
                + f": no result in {case_timeout:g} s, driver killed; repro: bin/fuzz --case {stuck} --lang {lang}")
            results[stuck] = {"id": stuck, "kind": "hang",
                              "text": f"no result within {case_timeout:g} s (the driver was killed)"}
            todo = rest[1:]
            continue
        if code == 0 and got == 0:
            raise SystemExit(f"fuzz: the {lang} driver printed nothing:\n{err.decode('utf-8', 'replace')[-3000:]}")
        tail = err.decode("utf-8", "replace").strip().splitlines()
        tail = [t for t in tail if not t.startswith("PANIC")][-6:]
        results[stuck] = {"id": stuck, "kind": "crash",
                          "text": f"driver exited ({code}): " + " | ".join(tail)[:1500]}
        todo = rest[1:]
    return results


# --- comparing ---

def verdict(case: dict, res: dict | None) -> str | None:
    """None when the result agrees with Lean; else what is wrong."""
    if res is None:
        return "no result"
    kind, text = res["kind"], res["text"]
    exp = case["expect"]
    # Kind `deep` (a spine past the host stack): generated code recurses
    # plainly, and a call too deep for the host raises the runtime's named
    # error (docs/limitations.md, "Recursion depth"). That is an accepted
    # outcome; any other crash, a hang or a wrong output is not.
    if (kind == "crash" and case["id"].startswith("deep:")
            and "leanto: recursion too deep in " in text):
        return None
    if kind in ("crash", "hang"):
        return kind
    if exp == "ok":
        if kind == "reject":
            return "rejected what Lean accepts"
        return None if text == case["out"] else "wrong output"
    if exp == "reject":
        return None if kind == "reject" else "accepted what Lean rejects"
    if exp == "lenient":
        return None if kind == "reject" or text == case["out"] else "wrong output"
    return None  # lenient-reject: anything but a crash or a hang


def category(case: dict, problem: str) -> str:
    kind = case["id"].split(":")[0]
    note = case.get("note", "")
    if kind == "bad":
        # the mutation (its note names the spelling or field it broke)
        return f"{kind}:{note}:{problem}"
    return f"{kind}:{case['probe']}:{problem}"


@dataclass
class Expected:
    lang: str
    pattern: str
    audit: str
    contains: str = ""
    seen: int = 0


def load_expected() -> list[Expected]:
    path = ROOT / "tests/fuzz/expected.tsv"
    out = []
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            cols = line.split("\t")
            # the 4th column, a text the input must contain, with \uXXXX escapes
            contains = cols[3].encode("ascii").decode("unicode_escape") if len(cols) > 3 else ""
            out.append(Expected(cols[0], cols[1], cols[2], contains))
    return out


def match_expected(expected: list[Expected], lang: str, cat: str, case: dict) -> Expected | None:
    for e in expected:
        if (e.lang == "*" or lang in e.lang.split(",")) and cat.startswith(e.pattern) \
                and e.contains in case["input"]:
            return e
    return None


@dataclass
class Failure:
    lang: str
    case: dict
    res: dict | None
    problem: str
    cat: str
    seed: int | None
    minimal: dict | None = None
    minimal_res: dict | None = None
    xfail: Expected | None = None
    extra: list[str] = field(default_factory=list)


def shrink(fs: list[Failure], cmds: dict[str, list[str]], work: Path, case_timeout: float) -> None:
    """For each failure, the smallest size (same kind and case seed) that
    still fails the same way: one Gen.lean run and one run per language."""
    want: dict[str, list[str]] = {}
    # a hang is not shrunk: each smaller size could cost another case timeout
    fs = [f for f in fs if f.problem != "hang"]
    for f in fs:
        kind, cs, size = f.case["id"].split(":")
        want.setdefault(f.lang, []).extend(f"{kind}:{cs}:{s}" for s in range(int(size)))
    ids = sorted({i for l in want.values() for i in l})
    if not ids:
        return
    cases = {c["id"]: c for c in gen_cases(work / "shrink.jsonl", ["--case", ",".join(ids)])}
    results: dict[str, dict[str, dict]] = {}
    for lang, lids in want.items():
        results[lang] = run_driver(cmds[lang], [cases[i] for i in dict.fromkeys(lids)], work, lang, case_timeout)
    for f in fs:
        kind, cs, size = f.case["id"].split(":")
        for s in range(int(size)):
            c = cases[f"{kind}:{cs}:{s}"]
            r = results[f.lang].get(c["id"])
            p = verdict(c, r)
            # the same failure: a `bad` case of another size breaks its JSON another way
            if p is not None and category(c, p) == f.cat:
                f.minimal, f.minimal_res = c, r
                break


def clip(s: str, n: int = 600) -> str:
    return s if len(s) <= n else s[:n] + f"… ({len(s)} chars)"


def field_diff(want: str, got: str) -> str | None:
    """The top-level fields where two JSON objects differ (`field: lean ≠ got`)."""
    try:
        w, g = json.loads(want), json.loads(got)
    except json.JSONDecodeError:
        return None
    if not isinstance(w, dict) or not isinstance(g, dict):
        return None
    out = []
    for k in list(w) + [k for k in g if k not in w]:
        if w.get(k, "<missing>") != g.get(k, "<missing>"):
            out.append(f"{k}: {json.dumps(w.get(k, '<missing>'), ensure_ascii=False)} ≠ "
                       f"{json.dumps(g.get(k, '<missing>'), ensure_ascii=False)}")
    return "; ".join(out) or None


def describe(f: Failure) -> str:
    c = f.minimal or f.case
    r = f.minimal_res if f.minimal else f.res
    lines = [f"[{f.lang}] {f.problem}: {c['id']} ({c['probe']}{', ' + c['note'] if c.get('note') else ''})"]
    if f.seed is not None:
        lines.append(f"  seed {f.seed}; found as {f.case['id']}" + (", shrunk" if f.minimal else ""))
    lines.append(f"  input:    {clip(c['input'])}")
    if c["expect"] in ("ok", "lenient"):
        lines.append(f"  lean:     {clip(c['out'])}")
    else:
        lines.append(f"  lean:     {c['expect']}")
    if r is not None:
        lines.append(f"  {f.lang + ':':<9} {r['kind']} {clip(r['text'])}")
        diff = field_diff(c.get("out", ""), r["text"]) if r["kind"] == "ok" else None
        if diff:
            lines.append(f"  differs:  {clip(diff, 1500)}")
    lines.append(f"  repro:    bin/fuzz --case {c['id']} --lang {f.lang}")
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(prog="bin/fuzz", description=__doc__.split("\n\n")[0])
    ap.add_argument("--seed", type=int, help="first seed (default: random)")
    ap.add_argument("--count", type=int, default=400, help="cases per seed (default 400)")
    ap.add_argument("--lang", default=",".join(LANGS), help="languages (default all: ts,rb,py,java,go,rs)")
    ap.add_argument("--time", type=float, help="keep going with new seeds for this many seconds")
    ap.add_argument("--max-size", type=int, default=30, help="largest size (default 30)")
    ap.add_argument("--kinds", help="only these kinds of case (Gen.lean: nat,int,uint,opt,char,str,...)")
    ap.add_argument("--case", help="replay these case ids (as printed by a repro line)")
    ap.add_argument("--no-shrink", action="store_true")
    ap.add_argument("--case-timeout", type=float, default=CASE_TIMEOUT,
                    help=f"seconds a driver may spend on one case before it counts as a hang (default {CASE_TIMEOUT:g})")
    ap.add_argument("--java-classes", help="compiled tests/java/gen (bin/test passes its own)")
    ap.add_argument("--out", default=str(ROOT / ".lake/fuzz"), help="work directory (default .lake/fuzz)")
    ap.add_argument("--max-report", type=int, default=3, help="failures printed per category (default 3)")
    a = ap.parse_args()

    langs = [l for l in a.lang.split(",") if l]
    work = Path(a.out).resolve()
    work.mkdir(parents=True, exist_ok=True)
    expected = load_expected()
    cmds = build(langs, work, a.java_classes)
    start = time.time()
    seed = a.seed if a.seed is not None else random.randrange(1, 2 ** 31)
    failures: list[Failure] = []
    ncases = 0
    seeds = []
    while True:
        if a.case:
            log(f"== fuzz: cases {a.case}")
            cases = gen_cases(work / "cases.jsonl", ["--case", a.case])
            run_seed = None
        else:
            log(f"== fuzz: seed {seed}, {a.count} cases, sizes 0..{a.max_size} (Gen.lean)")
            gargs = ["--seed", str(seed), "--count", str(a.count), "--max-size", str(a.max_size)]
            if a.kinds:
                gargs += ["--kinds", a.kinds]
            cases = gen_cases(work / "cases.jsonl", gargs)
            run_seed = seed
            seeds.append(seed)
        ncases += len(cases)
        for lang in langs:
            t0 = time.time()
            results = run_driver(cmds[lang], cases, work, lang, a.case_timeout, run_seed)
            bad = 0
            for c in cases:
                p = verdict(c, results.get(c["id"]))
                if p is None:
                    continue
                bad += 1
                cat = category(c, p)
                failures.append(Failure(lang, c, results.get(c["id"]), p, cat, run_seed,
                                        xfail=match_expected(expected, lang, cat, c)))
            log(f"   {lang}: {len(cases) - bad}/{len(cases)} agree with Lean ({time.time() - t0:.1f} s)")
        if a.case or a.time is None or time.time() - start > a.time:
            break
        seed += 1

    # one report per (language, category): the first failure, shrunk
    by_cat: dict[tuple[str, str], list[Failure]] = {}
    for f in failures:
        by_cat.setdefault((f.lang, f.cat + (f" [{f.xfail.audit}]" if f.xfail else "")), []).append(f)
    unexpected = 0
    if failures:
        log(f"\n== fuzz: {len(failures)} divergences in {len(by_cat)} categories")
    if not a.no_shrink and not a.case:
        shrink([f for fs in by_cat.values() if fs[0].xfail is None for f in fs[:a.max_report]], cmds, work,
               a.case_timeout)
    for (lang, cat), fs in sorted(by_cat.items()):
        xf = fs[0].xfail
        if xf is not None:
            xf.seen += len(fs)
        else:
            unexpected += len(fs)
        tag = f"expected ({xf.audit})" if xf else "UNEXPECTED"
        log(f"\n-- {lang} {cat}: {len(fs)} case(s), {tag}")
        for f in fs[:a.max_report]:
            log(describe(f))
    (work / "failures.jsonl").write_text("".join(json.dumps({
        "lang": f.lang, "category": f.cat, "problem": f.problem, "seed": f.seed,
        "case": f.minimal or f.case, "result": f.minimal_res if f.minimal else f.res,
        "expected": f.xfail.audit if f.xfail else None}, ensure_ascii=False) + "\n" for f in failures),
        encoding="utf-8")
    took = time.time() - start
    log(f"\n== fuzz: {ncases} cases x {len(langs)} languages in {took:.0f} s; seeds {seeds or '-'}; "
        f"{unexpected} unexpected divergences, {len(failures) - unexpected} expected")
    if unexpected:
        log(f"   (details: {work / 'failures.jsonl'})")
    return 1 if unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
