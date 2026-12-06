"""Fixtures.Batch14 (v0.4 plan item 14: HashMap.alter/modify, lambdas in an
array literal and returning lambdas, recursion through Option.map, fun (k, _),
subscripted locals, a field named out, a constructor named like its type):
summary(s, k) for every case of tests/vectors/batch14.json (Lean's results,
tests/vectors/Batch14.lean) must equal Lean's."""

import json
from pathlib import Path

from gen.fixtures import batch14


def test_batch14_agrees_with_lean() -> None:
    cases = json.loads((Path(__file__).parent / "../vectors/batch14.json").read_text(encoding="utf-8"))["cases"]
    for c in cases:
        assert batch14.summary(c["s"], int(c["k"])) == c["result"], (c["s"], c["k"])
