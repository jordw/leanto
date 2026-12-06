"""Fixtures.Nat53Keys: maps and sets keyed by Nat53 and Int53 (the ids,
counts and times docs/guide.md recommends them for). summary(s, k) for
every case of tests/vectors/nat53keys.json (Lean's results,
tests/vectors/Nat53Keys.lean) must equal Lean's."""

import json
from pathlib import Path

from gen.fixtures import nat53_keys


def test_maps_keyed_by_nat53_agree_with_lean() -> None:
    v = json.loads((Path(__file__).parent / "../vectors/nat53keys.json").read_text(encoding="utf-8"))
    for c in v["cases"]:
        assert nat53_keys.summary(c["s"], int(c["k"])) == c["result"], (c["s"], c["k"])
