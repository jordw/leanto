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


def produced() -> dict[str, str]:
    """Primitive names the compiler produces, with where."""
    out: dict[str, str] = {}
    for f in [ROOT / "Leanto/Lower.lean", *sorted((ROOT / "Leanto/Lower").glob("*.lean"))]:
        for m in re.finditer(r"\(``?[\w.!?'₀]+(?:\s*\+\+[^,]*)?, \"([a-z][a-z0-9_]*)\"", f.read_text()):
            out.setdefault(m.group(1), f"{f.relative_to(ROOT)} (table)")
    for f in sorted((ROOT / "Leanto").rglob("*.lean")):
        for m in re.finditer(r"prim \"([a-z][a-z0-9_]*)\"", f.read_text()):
            out.setdefault(m.group(1), str(f.relative_to(ROOT)))
    return out


def handled() -> dict[str, str]:
    """Primitive names a printer matches on, with where."""
    out: dict[str, str] = {}
    for b in BACKENDS:
        f = ROOT / f"Leanto/Backend/{b}.lean"
        text = f.read_text()
        for pat in (r"\|\s*\"([a-z][a-z0-9_]*)\"", r"\(\"([a-z][a-z0-9_]*)\",\s*\""):
            for m in re.finditer(pat, text):
                out.setdefault(m.group(1), str(f.relative_to(ROOT)))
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
        if name in covered or name in NOT_PRIMS:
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
