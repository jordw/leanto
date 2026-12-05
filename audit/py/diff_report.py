"""Compare each probe module's `report()` (generated Python) with the text
Lean printed for `#eval IO.print report` while building the probes.

    python3 audit/py/diff_report.py [Module ...]

Lean's output is read from probe/.lake/build.log (written by probe/run.sh)."""
import importlib, re, sys, traceback
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
log = (here / "probe/.lake/build.log").read_text()
expected: dict[str, str] = {}
cur = None
for line in log.splitlines(keepends=True):
    m = re.match(r"== (\w+)(.*)", line)
    if m:
        cur = m.group(1)
        expected[cur] = m.group(2).lstrip() + ("\n" if not m.group(2).endswith("\n") else "")
        expected[cur] = expected[cur].lstrip(" ")
    elif cur:
        expected[cur] += line
args = sys.argv[1:]
if "--no-digit-limit" in args:  # to see past the 4300-digit crash (F1)
    args.remove("--no-digit-limit")
    sys.set_int_max_str_digits(0)
mods = args or sorted(expected)
for name in mods:
    snake = re.sub(r"(?<=[a-z0-9])([A-Z])", r"_\1", name).lower()
    try:
        mod = importlib.import_module(f"gen.probe.{snake}")
        got = mod.report()
    except BaseException as e:
        print(f"{name}: CRASH {type(e).__name__}: {str(e)[:200]}")
        continue
    want = expected[name].rstrip("\n")
    got = got.rstrip("\n")
    if got == want:
        print(f"{name}: same as Lean ({len(want.splitlines())} lines)")
    else:
        print(f"{name}: DIFFERS")
        w, g = want.splitlines(), got.splitlines()
        for i in range(max(len(w), len(g))):
            a = w[i] if i < len(w) else "<none>"
            b = g[i] if i < len(g) else "<none>"
            if a != b:
                print(f"  lean:   {a[:300]}\n  python: {b[:300]}")
