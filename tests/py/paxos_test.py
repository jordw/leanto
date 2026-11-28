"""Single-decree Paxos (Examples/Paxos.lean; port of tests/ts/paxos.test.ts):
the protocol and its simulated cluster are generated from Lean. Every run
must match Lean's own run of the same seed exactly (tests/vectors/paxos.json,
from tests/vectors/Paxos.lean)."""

import json
from pathlib import Path
from typing import Any

from gen.examples import paxos as P

RUNS: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/paxos.json").read_text())


def test_generated_paxos_reproduces_every_lean_run_exactly() -> None:
    assert len(RUNS) == 240
    for r in RUNS:
        cfg = P.Config(size=int(r["size"]), drop_pct=int(r["dropPct"]), timeout_pct=int(r["timeoutPct"]))
        c = P.simulate(cfg, int(r["seed"]), int(r["steps"]))
        actual: dict[str, Any] = {
            "chosen": list(P.cluster_chosen(c)),
            "agrees": P.cluster_agrees(c),
            "delivered": str(c.delivered),
            "dropped": str(c.dropped),
            "inflight": str(len(c.inflight)),
            "finalSeed": str(c.seed),
            "ballots": [str(n.ballot.round) for n in c.nodes],
        }
        expected = {k: r[k] for k in actual}
        assert actual == expected, f"size {r['size']} seed {r['seed']} steps {r['steps']}"


def test_agreement_holds_on_many_more_seeds_than_the_vectors_cover() -> None:
    cfg = P.Config(size=5, drop_pct=20, timeout_pct=5)
    for seed in range(500):
        c = P.simulate(cfg, seed, 600)
        assert P.cluster_agrees(c), f"seed {seed}: {P.cluster_chosen(c)}"
