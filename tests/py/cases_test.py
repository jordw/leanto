"""Fixtures/Cases.lean, replayed by name (port of tests/ts/cases.test.ts):
`run(which, arg)` must give Lean's result for every case in
tests/vectors/cases.json."""

import json
from pathlib import Path
from typing import Any

from gen.fixtures import cases as C

V: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/cases.json").read_text())


def test_named_cases_reproduce_lean() -> None:
    for c in V:
        assert C.run(c["which"], c["arg"]) == c["result"], f"{c['which']}({c['arg']!r})"
