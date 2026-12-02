"""`bin/test --perf`'s verdict: how each benchmark's time grows in each
language against Lean's.

Reads `<dir>/<lang>.tsv` (`bench<TAB>n<TAB>seconds per call`, written by
tests/perf/Perf.lean and the runners in tests/<lang>/) and fits each
benchmark's growth exponent: the slope of log(time) against log(n), 1 for
linear, 2 for quadratic. A language is worse than Lean on a benchmark when
its exponent is clearly above Lean's class (Lean's exponent rounded; see
`verdict`), or it stopped before the largest size because one call took
over 2 s. An exponent in between is reported, not judged. docs/costs.md's
"Worse than Lean" column says which languages are expected to be worse on
each benchmark; any difference, either way, fails: a regression, or a fix
whose row should be updated. Prints the exponents as a Markdown table."""

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import costs  # noqa: E402

ORDER = ["ts", "rb", "py", "java", "go", "rs"]
NAMES = {v: k for k, v in costs.LANGS.items()}
# how far above Lean's class a language's exponent must be to count as
# worse; between CLEAR - BAND and CLEAR it is reported, not judged
CLEAR = 0.65
BAND = 0.3


def verdict(e: float | None, el: float) -> str:
    """`worse`, `same` or `unclear`: language exponent `e` against Lean's
    `el`, rounded to its class (1 linear, 2 quadratic). Copying a large
    array also misses the cache, so a quadratic language often measures
    above 2: only the distance above Lean's class counts."""
    if e is None:
        return "unclear"
    d = e - max(round(el), 1)
    return "worse" if d > CLEAR else "unclear" if d > CLEAR - BAND else "same"


def read(path: Path) -> dict[str, dict[int, float]]:
    out: dict[str, dict[int, float]] = {}
    if not path.exists():
        return out
    for line in path.read_text().splitlines():
        parts = line.split("\t")
        if len(parts) == 3:
            out.setdefault(parts[0], {})[int(parts[1])] = float(parts[2])
    return out


def slope(points: dict[int, float]) -> float | None:
    pts = [(math.log(n), math.log(max(t, 1e-9))) for n, t in sorted(points.items())]
    if len(pts) < 2:
        return None
    mx = sum(x for x, _ in pts) / len(pts)
    my = sum(y for _, y in pts) / len(pts)
    return sum((x - mx) * (y - my) for x, y in pts) / sum((x - mx) ** 2 for x, _ in pts)


def main() -> int:
    d = Path(sys.argv[1])
    langs = [lang for lang in ORDER if (d / f"{lang}.tsv").exists()]
    lean = read(d / "lean.tsv")
    data = {lang: read(d / f"{lang}.tsv") for lang in langs}
    expected: dict[str, set[str]] = {}
    for r in costs.rows():
        for b in costs.benches(r):
            expected[b] = costs.worse(r)
    sizes = {ln.split("\t")[0]: [int(x) for x in ln.split("\t")[1].split()]
             for ln in (costs.ROOT / "tests/perf/benches.tsv").read_text().splitlines()
             if ln.strip() and not ln.startswith("#")}
    print("| benchmark | Lean | " + " | ".join(NAMES[lang] for lang in langs) + " |")
    print("|---|---|" + "---|" * len(langs))
    problems: list[str] = []
    warnings: list[str] = []
    for b, ns in sizes.items():
        el = slope(lean.get(b, {}))
        if el is None:
            problems.append(f"{b}: no Lean timings")
            continue
        cells: list[str] = []
        for lang in langs:
            pts = data[lang].get(b, {})
            e = slope(pts)
            stopped = len(pts) < len(ns)
            if e is None and not stopped:
                problems.append(f"{b}: no {NAMES[lang]} timings")
                cells.append("?")
                continue
            v = "worse" if stopped else verdict(e, el)
            unclear, worse = v == "unclear", v == "worse"
            want = lang in expected.get(b, set())
            mark = (" **worse**" if worse else "") + (" (stopped)" if stopped else "") + (" (unclear)" if unclear else "")
            cells.append(("—" if e is None else f"{e:.2f}") + mark)
            if unclear:
                warnings.append(f"{b}: {NAMES[lang]}'s exponent {e:.2f} (Lean {el:.2f}) is between classes: not judged")
            elif worse and not want:
                problems.append(f"{b}: {NAMES[lang]} grows faster than Lean ({e if e is None else round(e, 2)} "
                                f"vs {el:.2f}), and docs/costs.md does not say so")
            elif want and not worse:
                problems.append(f"{b}: docs/costs.md says {NAMES[lang]} is worse than Lean, but it grows as "
                                f"Lean does ({e:.2f} vs {el:.2f}): update the row")
        print(f"| `perf.{b}` | {el:.2f} | " + " | ".join(cells) + " |")
    for w in warnings:
        print("warning: " + w, file=sys.stderr)
    for p in problems:
        print(p, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
