"""Fixtures.NestedFold: lists built by `::` in folds and loops nested in one
another (Leanto/InPlace.lean). check_at(w, n) for every case of
tests/vectors/nestedfold.json (Lean's results,
tests/vectors/NestedFold.lean) must equal Lean's."""

import json
from pathlib import Path

from gen.fixtures import nested_fold


def test_nested_folds_agree_with_lean() -> None:
    v = json.loads((Path(__file__).parent / "../vectors/nestedfold.json").read_text(encoding="utf-8"))
    assert v["cases"]
    for c in v["cases"]:
        assert nested_fold.check_at(c["w"], int(c["n"])) == c["result"], (c["w"], c["n"])
