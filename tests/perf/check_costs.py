"""bin/test's check that docs/costs.md is complete: every primitive the
compiler produces (the tables in Leanto/Lower/, `prim "…"` anywhere in
Leanto/) or a printer handles (Leanto/Backend/*.lean) has a row, every row's
primitive still exists, and every scaling benchmark (tests/perf/benches.tsv)
is measured by exactly one row and run by `Fixtures.Perf.runPerf` and the
correctness vectors (tests/vectors/Cases.lean). Exits 1 with the problems."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import costs  # noqa: E402

ROOT = costs.ROOT
BACKENDS = ["TS", "Ruby", "Python", "Java", "Go", "Rust"]
# `uint<bits>_<op>`: the printers match on `<op>` alone
UINT_OPS = {"add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr", "not", "eq", "lt", "le",
            "to_nat", "of_nat"}
# strings the patterns above find that are not primitives: `Ordering`'s
# constructors (`orderingTests`, Leanto/Lower/)
NOT_PRIMS = {"gt"}
# Marker ops: the compiler introduces each as a placeholder and erases it before
# any printer runs, or (Rust) the Rust printer introduces it and prints it as
# code, never as its name. Proved by the code cited and by grepping the generated
# trees (tests/*/gen) for the name: no occurrence. Exempt; anything else still fails.
INTERNAL = {
    "&keep": "Rust printer marker: Rust.lean introduces it, prints it as a clone or borrow",
    "&lam": "Rust printer marker: Rust.lean introduces it, prints it as an Arc closure",
    "&try": "Rust printer marker: Rust.lean prints it as `?` (its own arm)",
    "__own?": "Own placeholder: Own.lean resolveE replaces it by its argument or array_own",
    "__freeze?": "Own placeholder: Own.lean resolveE replaces it by its argument or a freeze",
    "__fz": "Own placeholder argument of __freeze?: only read by resolveE, never printed",
    "__adopt": "Own placeholder let: Own.lean resolveB turns it into an assign or drops it",
    "unwind·": "Unrecurse placeholder return: atBases replaces it with the base value",
}


def prim_names() -> set[str]:
    """Every primitive name Leanto/IR/Prim.lean defines: the constructors of
    `Prim`, and `float_<op>` / `tmap_<op>` for the FloatPrim / TmapPrim
    sub-inductives (the uint/sint families are not listed)."""
    text = (ROOT / "Leanto/IR/Prim.lean").read_text()
    names: set[str] = set()
    for ind, prefix in (("inductive FloatPrim where", "float_"), ("inductive TmapPrim where", "tmap_"),
                        ("inductive Prim where", "")):
        body = text.split(ind, 1)[1].split("deriving", 1)[0]
        for m in re.finditer(r"^  \| («[^»]+»|[A-Za-z_][\w]*)\s*$", body, re.M):
            names.add(prefix + m.group(1).strip("«»"))
        if ind.endswith("Prim where") and prefix == "":
            # the Prim body continues past the families' own inductives
            pass
    return names


def ctor_uses(text: str, names: set[str]) -> set[str]:
    """Primitive names a Lean file spells as constructors: `.nat_add`,
    `Prim.float .add`, `.tmap .get`, `.«&lam»`."""
    out: set[str] = set()
    for m in re.finditer(r"(?<![\w.])\.(«[^»]+»|[A-Za-z_][\w?·']*)", text):
        n = m.group(1).strip("«»")
        if n in names:
            out.add(n)
    for m in re.finditer(r"\b(?:IR\.)?Prim\.(float|tmap)\s+\.([A-Za-z_][\w?']*)", text):
        n = f"{m.group(1)}_{m.group(2)}"
        if n in names:
            out.add(n)
    for m in re.finditer(r"(?<![\w.])\.(float|tmap)\s+\.([A-Za-z_][\w?']*)", text):
        n = f"{m.group(1)}_{m.group(2)}"
        if n in names:
            out.add(n)
    return out


def produced() -> dict[str, str]:
    """Primitive names the compiler produces, with where."""
    out: dict[str, str] = {}
    for f in [ROOT / "Leanto/Lower.lean", *sorted((ROOT / "Leanto/Lower").glob("*.lean"))]:
        for m in re.finditer(r"\(``?[\w.!?'₀]+(?:\s*\+\+[^,]*)?, \"([a-z][a-z0-9_]*)\"", f.read_text()):
            out.setdefault(m.group(1), f"{f.relative_to(ROOT)} (table)")
    names = prim_names()
    for f in sorted((ROOT / "Leanto").rglob("*.lean")):
        if f.name == "Prim.lean":
            continue
        text = f.read_text()
        for m in re.finditer(r"prim \"([a-z][a-z0-9_]*)\"", text):
            out.setdefault(m.group(1), str(f.relative_to(ROOT)))
        for n in ctor_uses(text, names):
            out.setdefault(n, str(f.relative_to(ROOT)))
    return out


def handled() -> dict[str, str]:
    """Primitive names a printer matches on, with where."""
    out: dict[str, str] = {}
    names = prim_names()
    for b in BACKENDS:
        f = ROOT / f"Leanto/Backend/{b}.lean"
        text = f.read_text()
        for pat in (r"\|\s*\"([a-z][a-z0-9_]*)\"", r"\(\"([a-z][a-z0-9_]*)\",\s*\""):
            for m in re.finditer(pat, text):
                out.setdefault(m.group(1), str(f.relative_to(ROOT)))
        for n in ctor_uses(text, names):
            out.setdefault(n, str(f.relative_to(ROOT)))
    return out


def main() -> int:
    problems: list[str] = []
    rows = costs.rows()
    covered: dict[str, int] = {}
    for r in rows:
        for p in costs.prims(r):
            if p in covered:
                problems.append(f"docs/costs.md:{r.line}: `{p}` is also in the row at line {covered[p]}")
            covered[p] = r.line
    found = produced() | handled()
    for name, where in sorted(found.items()):
        if name in covered or name in NOT_PRIMS or name in INTERNAL:
            continue
        if name in UINT_OPS and f"uint8_{name}" in covered:
            continue
        problems.append(f"{where}: primitive `{name}` has no row in docs/costs.md")
    for p, line in sorted(covered.items()):
        if p not in found and not p.startswith("uint"):
            problems.append(f"docs/costs.md:{line}: `{p}` is not a primitive any more")
    # benchmarks
    listed = [ln.split("\t")[0] for ln in (ROOT / "tests/perf/benches.tsv").read_text().splitlines()
              if ln.strip() and not ln.startswith("#")]
    rows_of: dict[str, list[int]] = {}
    for r in rows:
        for b in costs.benches(r):
            rows_of.setdefault(b, []).append(r.line)
    perf = (ROOT / "Fixtures/Perf.lean").read_text()
    vectors = (ROOT / "tests/vectors/Cases.lean").read_text()
    for b in listed:
        if len(rows_of.get(b, [])) != 1:
            problems.append(f"tests/perf/benches.tsv: `perf.{b}` is in {len(rows_of.get(b, []))} rows of "
                            "docs/costs.md (one expected)")
        if f'| "{b}" =>' not in perf:
            problems.append(f"Fixtures/Perf.lean: `runPerf` does not run `{b}`")
        if f'"{b}"' not in vectors:
            problems.append(f"tests/vectors/Cases.lean: `perf.{b}` has no correctness vectors")
    for b, lines in sorted(rows_of.items()):
        if b not in listed:
            problems.append(f"docs/costs.md:{lines[0]}: `perf.{b}` is not in tests/perf/benches.tsv")
    for p in problems:
        print(p, file=sys.stderr)
    if not problems:
        print(f"docs/costs.md: {len(covered)} primitives, {len(rows_of)} benchmarks, complete")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
