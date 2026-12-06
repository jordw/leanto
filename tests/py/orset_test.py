"""Observed-remove set (Examples/ORSet.lean; port of tests/ts/orset.test.ts):
replicas, their operations and merges are generated from Lean. Every run must
end with the replica states Lean computed (tests/vectors/orset.json, from
tests/vectors/ORSet.lean)."""

import json
from pathlib import Path
from typing import Any

from gen.examples import or_set as O

RUNS: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/orset.json").read_text())
ELEMS = ["a", "b", "c", "d", "", "é", "𝄞"]


def op(o: dict[str, str]) -> O.Op:
    if o["op"] == "add":
        return O.OpAdd(replica=int(o["replica"]), elem=o["elem"])
    if o["op"] == "remove":
        return O.OpRemove(replica=int(o["replica"]), elem=o["elem"])
    return O.OpMerge(dst=int(o["dst"]), src=int(o["src"]))


def test_generated_or_set_reproduces_every_lean_run() -> None:
    assert len(RUNS) == 120
    for k, r in enumerate(RUNS):
        rs = O.run(int(r["n"]), tuple(op(o) for o in r["ops"]))
        actual = [{"elements": sorted(O.state_elements(x.state)), "clock": str(x.clock),
                   "adds": str(len(x.state.adds)), "removed": str(len(x.state.removed))} for x in rs]
        expected = [{**x, "elements": sorted(x["elements"])} for x in r["replicas"]]
        assert actual == expected, f"run {k}"
        for i, x in enumerate(rs):
            for e in ELEMS:
                assert O.state_contains(x.state, e) == (e in r["replicas"][i]["elements"]), f"run {k} replica {i} {e}"
