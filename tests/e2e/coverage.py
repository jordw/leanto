#!/usr/bin/env python3
"""The end-to-end count (docs/end-to-end.md, "Measuring it fast"): per language,
how many exported functions are proved end to end, with no hypothesis and
under the transcription hypothesis, and for the rest the first link of the
chain that fails. For Fixtures (its modules, as one set), and for each module
of Examples/.

    bin/dev bash tests/e2e/coverage.sh [options] [<Module>]

Options:
  --lang ts,rs,go,java,rb,py  the languages to measure (default: all six)
  --cache DIR            the verdict cache (default .lake/e2e-cache); link 1's
                         verdict of an unchanged function is read, not proved
                         (Leanto/E2eCache.lean). It serves this measurement only:
                         `gen --validate` never reads it.
  --no-cache             prove every transcription (what this script did before the
                         cache existed): `gen --validate`, one module at a time
  -j N                   modules in parallel (default: cores, and what --mem allows)
  --mem GB               memory one job may use (default 5); a job above it is
                         killed and reported, and the parallelism is what
                         the machine's memory holds of that
  --raw FILE             also write every function's verdict, one per line:
                         lang, module, function, verdict (proved, hypothesis, or
                         the failing link), reason
  --profile              print where the time went
  --only fixtures|examples
  --modules A,B,...      measure these modules (as the Fixtures set), not the lists
  <Module>               one module as a whole, as the script always did (not
                         sharded; the first positional argument)

Without a module, Fixtures is measured as the modules Fixtures.lean imports,
one `leanto batch` each, and Examples/ as its files, one each. A function
several modules export (a module's imports are exported with it) counts once.
"""
import collections, concurrent.futures, os, re, shutil, subprocess, sys, tempfile, threading, time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LANGS = ["ts", "rs", "go", "java", "rb", "py"]
NAMES = {"ts": "TypeScript", "rs": "Rust", "go": "Go", "java": "Java", "rb": "Ruby", "py": "Python"}


def parse(argv):
    o = dict(lang=LANGS, cache=os.path.join(ROOT, ".lake", "e2e-cache"), nocache=False, jobs=None,
             mem=5.0, raw=None, profile=False, only=None, modules=None, module=None)
    i = 0
    while i < len(argv):
        a = argv[i]
        def val():
            nonlocal i
            i += 1
            if i >= len(argv):
                sys.exit(f"coverage.sh: {a} needs a value")
            return argv[i]
        if a == "--lang": o["lang"] = val().split(",")
        elif a == "--cache": o["cache"] = os.path.abspath(val())
        elif a == "--no-cache": o["nocache"] = True
        elif a == "-j": o["jobs"] = int(val())
        elif a == "--mem": o["mem"] = float(val())
        elif a == "--raw": o["raw"] = os.path.abspath(val())
        elif a == "--profile": o["profile"] = True
        elif a == "--only": o["only"] = val()
        elif a == "--modules": o["modules"] = val().split(",")
        elif a in ("--help", "-h"): print(__doc__); sys.exit(0)
        elif a.startswith("-"): sys.exit(f"coverage.sh: unknown option {a}\n{__doc__}")
        elif o["module"] is None: o["module"] = a
        else: sys.exit("coverage.sh: one module only")
        i += 1
    bad = [l for l in o["lang"] if l not in LANGS]
    if bad: sys.exit(f"coverage.sh: --lang takes {','.join(LANGS)}, not {','.join(bad)}")
    return o


def imports(path):
    return [m.group(1) for m in re.finditer(r"^import\s+(\S+)", open(path).read(), re.M)]


def mod_file(m):
    return os.path.join(ROOT, *m.split(".")) + ".lean"


def shard_lists(o):
    """(fixtures modules, examples modules): the ones Fixtures.lean imports, and Examples/*.lean."""
    fx = [m for m in imports(os.path.join(ROOT, "Fixtures.lean")) if m != "Examples"]
    ex_in_fixtures = [m for m in imports(os.path.join(ROOT, "Examples.lean"))]
    ex_all = sorted("Examples." + f[:-5] for f in os.listdir(os.path.join(ROOT, "Examples")) if f.endswith(".lean"))
    return fx, ex_in_fixtures, ex_all


def mem_available_gb():
    try:
        for l in open("/sys/fs/cgroup/memory.max"):
            if l.strip().isdigit():
                return int(l) / 2**30
    except OSError:
        pass
    for l in open("/proc/meminfo"):
        if l.startswith("MemAvailable:"):
            return int(l.split()[1]) / 2**20
    return 8.0


def rss_of_group(pgid):
    """Resident set (GB) of every process of the group."""
    total = 0
    for p in os.listdir("/proc"):
        if not p.isdigit(): continue
        try:
            stat = open(f"/proc/{p}/stat").read()
            rest = stat[stat.rindex(")") + 2:].split()
            if int(rest[2]) != pgid: continue
            total += int(open(f"/proc/{p}/statm").read().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            continue
    return total / 2**30


class Shard:
    def __init__(self, module, langs, work, o):
        self.module, self.langs, self.o = module, langs, o
        self.dir = os.path.join(work, module)
        os.makedirs(self.dir, exist_ok=True)
        self.log = os.path.join(self.dir, "e2e.log")
        self.prof = os.path.join(self.dir, "profile.tsv")
        self.secs = 0.0
        self.peak = 0.0
        self.status = "ok"
        self.stats = []

    def run(self):
        jobs = os.path.join(self.dir, "jobs")
        with open(jobs, "w") as f:
            for l in self.langs:
                out = os.path.join(self.dir, l)
                extra = " --borrow-params" if l == "rs" else ""
                flag = "--validate" if self.o["nocache"] else f"--e2e-count {self.o['cache']}"
                f.write(f"\t{os.path.join(self.dir, l + '.err')}\tgen {self.module} --to {l} --out {out} {flag}{extra}\n")
        env = dict(os.environ, LEANTO_E2E_LOG=self.log, LEANTO_E2E_PROFILE=self.prof)
        t0 = time.time()
        p = subprocess.Popen(["lake", "exe", "leanto", "batch", jobs], cwd=os.path.join(ROOT, "dev"), env=env,
                             stdout=open(os.path.join(self.dir, "codes"), "w"), stderr=subprocess.STDOUT,
                             start_new_session=True)
        while p.poll() is None:
            time.sleep(0.5)
            r = rss_of_group(p.pid)
            self.peak = max(self.peak, r)
            if r > self.o["mem"]:
                os.killpg(p.pid, 9)
                p.wait()
                self.status = f"killed: {r:.1f} GB resident, over --mem {self.o['mem']}"
                break
        self.secs = time.time() - t0
        if self.status == "ok" and p.returncode != 0:
            self.status = f"leanto batch exited {p.returncode}"
        codes = [c for c in open(os.path.join(self.dir, "codes")).read().splitlines() if re.match(r"\d+\t", c)]
        if self.status == "ok" and any(not c.startswith("0\t") for c in codes):
            self.status = "a gen job failed: " + "; ".join(c for c in codes if not c.startswith("0\t"))
        for l in self.langs:
            try:
                for line in open(os.path.join(self.dir, l + ".err")):
                    if "e2e cache" in line: self.stats.append((l, line.strip()))
            except OSError:
                pass

    def rows(self):
        """(lang, function, link, why) for each exported function."""
        out = []
        try:
            for line in open(self.log):
                p = line.rstrip("\n").split("\t")
                out.append((p[0], p[1], p[2], p[3] if len(p) > 3 else ""))
        except OSError:
            pass
        return out

    def profile(self):
        d = collections.Counter()
        try:
            for line in open(self.prof):
                l, m, ph, ms = line.rstrip("\n").split("\t")
                d[ph] += int(ms)
        except OSError:
            pass
        return d


def run_all(shards, o):
    n = o["jobs"] or max(1, min(os.cpu_count() or 1, int(mem_available_gb() // o["mem"])))
    n = min(n, len(shards))
    sizes = {s.module: os.path.getsize(mod_file(s.module)) if os.path.exists(mod_file(s.module)) else 0 for s in shards}
    order = sorted(shards, key=lambda s: -sizes[s.module])
    print(f"coverage: {len(shards)} module(s), {n} at a time, {', '.join(NAMES[l] for l in shards[0].langs) if shards else ''}", flush=True)
    done = 0
    lock = threading.Lock()
    def one(s):
        nonlocal done
        s.run()
        with lock:
            done += 1
            print(f"  [{done}/{len(shards)}] {s.module}: {s.secs:.0f} s, peak {s.peak:.1f} GB"
                  + ("" if s.status == "ok" else f"  ** {s.status}"), flush=True)
    with concurrent.futures.ThreadPoolExecutor(n) as ex:
        list(ex.map(one, order))


def own_functions(shards, rows_by_shard):
    """The functions a module declares: those it exports, but not those of the modules it imports."""
    own = {}
    names = {s.module for s in shards}
    for s in shards:
        fns = {(l, f) for (l, f, _, _) in rows_by_shard[s.module]}
        for imp in imports(mod_file(s.module)):
            if imp in rows_by_shard and imp in names:
                fns -= {(l, f) for (l, f, _, _) in rows_by_shard[imp]}
        own[s.module] = fns
    return own


def bucket(link):
    return "no hypothesis" if link == "proved" else "hypothesis" if link == "hypothesis" else "gap"


def table(title, langs, rows):
    """rows: lang -> {function: (link, why)}"""
    print(f"\n{title}")
    print("| | proved, no hypothesis | proved, under the hypothesis | proved end to end | of | first failing link of the rest |")
    print("|---|---|---|---|---|---|")
    for l in langs:
        r = rows.get(l, {})
        n = len(r)
        a = sum(1 for v in r.values() if v[0] == "proved")
        h = sum(1 for v in r.values() if v[0] == "hypothesis")
        rest = collections.Counter(v[0] for v in r.values() if v[0] not in ("proved", "hypothesis"))
        links = ", ".join(f"{k} {c}" for k, c in rest.most_common())
        pct = f" ({100 * (a + h) / n:.1f}%)" if n else ""
        print(f"| {NAMES[l]} | **{a}** | **{h}** | **{a + h}**{pct} | {n} | {links or '-'} |")


def gap_detail(langs, rows):
    for l in langs:
        r = rows.get(l, {})
        gaps = {f: v for f, v in r.items() if v[0] not in ("proved", "hypothesis")}
        if not gaps: continue
        print(f"\n{NAMES[l]}: {len(gaps)} not proved end to end")
        by = collections.Counter(v[0] for v in gaps.values())
        for link, c in by.most_common():
            print(f"  {c:5d}  {link}")
            why = collections.Counter(re.sub(r"changed \S+$", "changed it", re.sub(r"^\S+: ", "", v[1]))
                                      for v in gaps.values() if v[0] == link)
            for w, k in why.most_common(8):
                print(f"         {k:5d}  {w}")


def main():
    o = parse(sys.argv[1:])
    os.chdir(ROOT)
    langs = o["lang"]
    if not o["nocache"]:
        os.makedirs(o["cache"], exist_ok=True)
    work = tempfile.mkdtemp(prefix="leanto-e2e.")
    t_start = time.time()
    try:
        fx, ex_in_fx, ex_all = shard_lists(o)
        if o["module"]:
            fixtures, examples = [o["module"]], []
        elif o["modules"]:
            fixtures, examples = o["modules"], []
        else:
            fixtures = fx + ex_in_fx if o["only"] != "examples" else []
            examples = ex_all if o["only"] != "fixtures" else []
        fixtures = list(dict.fromkeys(fixtures))
        mods = list(dict.fromkeys(fixtures + examples))
        shards = [Shard(m, langs, work, o) for m in mods]
        run_all(shards, o)
        by = {s.module: s for s in shards}
        bad = [s for s in shards if s.status != "ok"]
        rows_by = {s.module: by[s.module].rows() for s in shards}
        # the Fixtures set: each function once (first verdict wins; a disagreement is reported)
        def union(ms):
            u = {l: {} for l in langs}
            clash = 0
            for m in ms:
                for (l, f, link, why) in rows_by[m]:
                    if f in u[l] and u[l][f][0] != link: clash += 1
                    u[l].setdefault(f, (link, why))
            return u, clash
        if fixtures:
            u, clash = union(fixtures)
            what = fixtures[0] if o["module"] else "Fixtures"
            table(f"{what}: exported functions proved end to end", langs, u)
            gap_detail(langs, u)
            if clash: print(f"\n({clash} function(s) have a different verdict in two modules that export them)")
        if examples:
            own = own_functions([by[m] for m in examples], rows_by)
            for l in langs:
                print(f"\nExamples/, {NAMES[l]}: each module's own exported functions")
                print("| module | functions | no hypothesis | under the hypothesis | proved end to end | proved completely |")
                print("|---|---|---|---|---|---|")
                comp = {"no hypothesis": [], "hypothesis": []}
                tot = [0, 0, 0]
                for m in examples:
                    r = {f: (lk, w) for (ll, f, lk, w) in rows_by[m] if ll == l and (l, f) in own[m]}
                    a = sum(1 for v in r.values() if v[0] == "proved")
                    h = sum(1 for v in r.values() if v[0] == "hypothesis")
                    n = len(r)
                    tot = [tot[0] + n, tot[1] + a, tot[2] + h]
                    verdict = "-" if n == 0 else "yes, with no hypothesis" if a == n else "yes, under the hypothesis" if a + h == n else "no"
                    if n and a == n: comp["no hypothesis"].append(m)
                    elif n and a + h == n: comp["hypothesis"].append(m)
                    print(f"| {m} | {n} | {a} | {h} | {a + h} | {verdict} |")
                print(f"| all | {tot[0]} | {tot[1]} | {tot[2]} | {tot[1] + tot[2]} | |")
                print(f"  proved completely with no hypothesis: {', '.join(comp['no hypothesis']) or 'none'}")
                print(f"  proved completely, some under the hypothesis: {', '.join(comp['hypothesis']) or 'none'}")
        if o["raw"]:
            with open(o["raw"], "w") as f:
                for s in shards:
                    for (l, fn, link, why) in rows_by[s.module]:
                        f.write(f"{l}\t{s.module}\t{fn}\t{link}\t{why}\n")
            print(f"\nverdicts written to {o['raw']}")
        stats = [(s.module, l, t) for s in shards for (l, t) in s.stats]
        if stats:
            hits = misses = 0
            for _, _, t in stats:
                m = re.search(r"(\d+) hit\(s\), (\d+) miss", t)
                if m: hits += int(m.group(1)); misses += int(m.group(2))
            print(f"\ncache: {hits} verdict(s) read, {misses} proved ({o['cache']})")
        wall = time.time() - t_start
        print(f"\nwall time {wall:.0f} s; {sum(s.secs for s in shards):.0f} s of jobs")
        if o["profile"]:
            ph = collections.Counter()
            for s in shards: ph.update(s.profile())
            print("where the jobs' time went (summed over modules and languages):")
            for k, v in ph.most_common():
                print(f"  {v / 1000:8.1f} s  {k}")
            for s in sorted(shards, key=lambda s: -s.secs)[:10]:
                print(f"  {s.secs:7.1f} s  {s.module} (peak {s.peak:.1f} GB)")
        if bad:
            print("\nFAILED modules (their functions are missing above):")
            for s in bad: print(f"  {s.module}: {s.status}")
            return 1
        return 0
    finally:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
