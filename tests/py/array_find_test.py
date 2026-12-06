"""Fixtures.ArrayFind (Array.find?, findSome?, findRev?, findSomeRev?, once
rejected as "types as values"): summary(s, k) for every case of
tests/vectors/arrayfind.json, computed by Lean with the library functions
(tests/vectors/ArrayFind.lean), must equal Lean's result."""

import json
from pathlib import Path

from gen.fixtures import array_find


def test_array_searches_agree_with_lean() -> None:
    cases = json.loads((Path(__file__).parent / "../vectors/arrayfind.json").read_text(encoding="utf-8"))
    for c in cases:
        assert array_find.summary(c["s"], int(c["k"])) == c["result"], (c["s"], c["k"])
