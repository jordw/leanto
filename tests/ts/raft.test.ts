// Raft (Examples/Raft.lean): the protocol and its simulated cluster are
// generated from Lean. Every run must match Lean's own run of the same seed
// exactly (tests/ts/vectors/raft.json, from tests/vectors/Raft.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import {
  type Cluster, type Config, Cluster_electionSafety, Cluster_leaderCompleteness, Cluster_leaders,
  Cluster_logMatching, Cluster_stateMachineSafety, Node_committed, simulate,
} from "./gen/Examples/Raft.ts";

interface Run {
  size: string; timeoutPct: string; heartbeatPct: string; clientPct: string; crashPct: string;
  partitionPct: string; dropPct: string; dupPct: string; seed: string; steps: string;
  leaders: [string, string][]; terms: string[]; committed: string[][]; logSizes: string[];
  delivered: string; dropped: string; duplicated: string; crashes: string; partitions: string;
  requests: string; inflight: string; finalSeed: string;
  electionSafety: boolean; logMatching: boolean; stateMachineSafety: boolean;
  leaderCompleteness: boolean;
}

const runs: Run[] = JSON.parse(
  readFileSync(new URL("./vectors/raft.json", import.meta.url), "utf8"));

function configOf(r: Run): Config {
  return {
    size: BigInt(r.size), timeoutPct: BigInt(r.timeoutPct), heartbeatPct: BigInt(r.heartbeatPct),
    clientPct: BigInt(r.clientPct), crashPct: BigInt(r.crashPct),
    partitionPct: BigInt(r.partitionPct), dropPct: BigInt(r.dropPct), dupPct: BigInt(r.dupPct),
  };
}

function summary(c: Cluster) {
  return {
    leaders: Cluster_leaders(c).map(([t, l]) => [String(t), String(l)]),
    terms: c.nodes.map((n) => String(n.currentTerm)),
    committed: c.nodes.map((n) => Node_committed(n).map((e) => `${e.term}:${e.cmd}`)),
    logSizes: c.nodes.map((n) => String(n.log.length)),
    delivered: String(c.delivered), dropped: String(c.dropped), duplicated: String(c.duplicated),
    crashes: String(c.crashes), partitions: String(c.partitions), requests: String(c.requests),
    inflight: String(c.inflight.length), finalSeed: String(c.seed),
    electionSafety: Cluster_electionSafety(c), logMatching: Cluster_logMatching(c),
    stateMachineSafety: Cluster_stateMachineSafety(c),
    leaderCompleteness: Cluster_leaderCompleteness(c),
  };
}

test(`generated Raft reproduces ${runs.length} Lean runs exactly`, () => {
  for (const r of runs) {
    const c = simulate(configOf(r), BigInt(r.seed), BigInt(r.steps));
    const { size: _s, timeoutPct: _t, heartbeatPct: _h, clientPct: _c, crashPct: _cr,
      partitionPct: _p, dropPct: _d, dupPct: _du, seed: _se, steps: _st, ...expected } = r;
    assert.deepEqual(summary(c), expected, `size ${r.size} seed ${r.seed} steps ${r.steps}`);
  }
});

test("runs elect leaders, commit entries and stay safe on more seeds", () => {
  const cfg: Config = {
    size: 5n, timeoutPct: 3n, heartbeatPct: 8n, clientPct: 5n, crashPct: 1n, partitionPct: 1n,
    dropPct: 10n, dupPct: 5n,
  };
  let committed = 0;
  for (let seed = 0n; seed < 200n; seed++) {
    const c = simulate(cfg, seed, 800n);
    const s = summary(c);
    assert.ok(s.electionSafety && s.logMatching && s.stateMachineSafety && s.leaderCompleteness,
      `seed ${seed}`);
    assert.ok(s.leaders.length > 0, `seed ${seed}: no leader`);
    if (c.committed.length > 0) committed++;
  }
  assert.ok(committed >= 190, `only ${committed} of 200 runs committed entries`);
});
