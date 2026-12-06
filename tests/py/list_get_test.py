"""Fixtures.ListGet (`xs[i]?` on a List, once an O(i)
loop): summary(s, k) for every case of
tests/vectors/listget.json, computed by Lean with the library functions
(tests/vectors/ListGet.lean), must equal Lean's result."""

import json
from pathlib import Path

from gen.fixtures import list_get


def test_list_lookups_agree_with_lean() -> None:
    cases = json.loads((Path(__file__).parent / "../vectors/listget.json").read_text(encoding="utf-8"))
    for c in cases:
        assert list_get.summary(c["s"], int(c["k"])) == c["result"], (c["s"], c["k"])
