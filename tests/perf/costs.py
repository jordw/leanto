"""docs/costs.md, read by the checks in tests/perf/: the table of what every
IR primitive and printer pattern costs in Lean and in each language.

`rows()` gives the table's rows; `prims(row)` the primitive names a row
covers (brace patterns expanded: `uint{8,16}_add` is `uint8_add` and
`uint16_add`); `benches(row)` the scaling benchmarks that measure it;
`worse(row)` the languages the row says cost asymptotically more than Lean,
as tests/perf/compare.py expects to measure them (a `(log n)` entry is
worse by a logarithmic factor only, which the benchmarks do not resolve)."""

import itertools
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
COSTS = ROOT / "docs/costs.md"
LANGS = {"TS": "ts", "Ruby": "rb", "Python": "py", "Java": "java", "Go": "go", "Rust": "rs"}


@dataclass
class Row:
    section: str
    cells: dict[str, str]
    line: int


def rows() -> list[Row]:
    out: list[Row] = []
    section = ""
    header: list[str] | None = None
    for i, line in enumerate(COSTS.read_text().splitlines(), 1):
        if line.startswith("## "):
            section, header = line[3:].strip(), None
            continue
        if not line.startswith("|"):
            header = None
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if header is None:
            header = cells
        elif not set(cells[0]) <= set("-: "):
            out.append(Row(section, dict(zip(header, cells)), i))
    return out


def expand(pattern: str) -> list[str]:
    parts = re.split(r"(\{[^}]*\})", pattern)
    choices = [p[1:-1].split(",") if p.startswith("{") else [p] for p in parts]
    return ["".join(c) for c in itertools.product(*choices)]


def prims(row: Row) -> list[str]:
    if row.section != "Primitives":
        return []
    names = re.findall(r"`([a-z0-9_{},]+)`", row.cells.get("Primitives", ""))
    return [x for n in names for x in expand(n)]


def benches(row: Row) -> list[str]:
    return re.findall(r"`perf\.([A-Za-z0-9]+)`", row.cells.get("Benchmarks", ""))


def worse(row: Row) -> set[str]:
    cell = row.cells.get("Worse than Lean", "")
    out: set[str] = set()
    for part in cell.split(","):
        part = part.strip()
        if "(log" in part:
            continue
        for name, lang in LANGS.items():
            if part.startswith(name):
                out.add(lang)
    return out
