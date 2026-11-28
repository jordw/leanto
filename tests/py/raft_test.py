"""Raft (Examples/Raft.lean; port of tests/ts/raft.test.ts): the protocol and
its simulated cluster are generated from Lean. Every run must match Lean's own
run of the same seed exactly (tests/vectors/raft.json, from
tests/vectors/Raft.lean)."""

import json
from pathlib import Path
from typing import Any

from gen.examples import raft as R

RUNS: list[dict[str, Any]] = json.loads((Path(__file__).parent / "../vectors/raft.json").read_text())
INPUTS = ("size", "timeoutPct", "heartbeatPct", "clientPct", "crashPct", "partitionPct", "dropPct",
          "dupPct", "seed", "steps")


def config_of(r: dict[str, Any]) -> R.Config:
    return R.Config(size=int(r["size"]), timeout_pct=int(r["timeoutPct"]),
                    heartbeat_pct=int(r["heartbeatPct"]), client_pct=int(r["clientPct"]),
                    crash_pct=int(r["crashPct"]), partition_pct=int(r["partitionPct"]),
                    drop_pct=int(r["dropPct"]), dup_pct=int(r["dupPct"]))


def summary(c: R.Cluster) -> dict[str, Any]:
    return {
        "leaders": [[str(t), str(l)] for t, l in R.cluster_leaders(c)],
        "terms": [str(n.current_term) for n in c.nodes],
        "committed": [[f"{e.term}:{e.cmd}" for e in R.node_committed(n)] for n in c.nodes],
        "logSizes": [str(len(n.log)) for n in c.nodes],
        "delivered": str(c.delivered), "dropped": str(c.dropped),
        "duplicated": str(c.duplicated), "crashes": str(c.crashes),
        "partitions": str(c.partitions), "requests": str(c.requests),
        "inflight": str(len(c.inflight)), "finalSeed": str(c.seed),
        "electionSafety": R.cluster_election_safety(c), "logMatching": R.cluster_log_matching(c),
        "stateMachineSafety": R.cluster_state_machine_safety(c),
        "leaderCompleteness": R.cluster_leader_completeness(c),
    }


def test_generated_raft_reproduces_every_lean_run_exactly() -> None:
    assert len(RUNS) == 180
    for r in RUNS:
        c = R.simulate(config_of(r), int(r["seed"]), int(r["steps"]))
        expected = {k: v for k, v in r.items() if k not in INPUTS}
        assert summary(c) == expected, f"size {r['size']} seed {r['seed']} steps {r['steps']}"


def test_runs_elect_leaders_commit_entries_and_stay_safe_on_more_seeds() -> None:
    cfg = R.Config(size=5, timeout_pct=3, heartbeat_pct=8, client_pct=5, crash_pct=1,
                   partition_pct=1, drop_pct=10, dup_pct=5)
    committed = 0
    for seed in range(200):
        c = R.simulate(cfg, seed, 800)
        s = summary(c)
        assert s["electionSafety"] and s["logMatching"] and s["stateMachineSafety"] and s["leaderCompleteness"], \
            f"seed {seed}"
        assert s["leaders"], f"seed {seed}: no leader"
        if c.committed:
            committed += 1
    assert committed >= 190, f"only {committed} of 200 runs committed entries"
