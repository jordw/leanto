// Single-decree Paxos (Examples/Paxos.lean): the protocol and its simulated
// cluster are generated from Lean. Every run must match Lean's own run of the
// same seed exactly (tests/ts/vectors/paxos.json, from tests/vectors/Paxos.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { Cluster_agrees, Cluster_chosen, simulate } from "./gen/Examples/Paxos.ts";

interface Run {
  size: string; dropPct: string; timeoutPct: string; seed: string; steps: string;
  chosen: (string | null)[]; agrees: boolean; delivered: string; dropped: string;
  inflight: string; finalSeed: string; ballots: string[];
}

const runs: Run[] = JSON.parse(
  readFileSync(new URL("./vectors/paxos.json", import.meta.url), "utf8"));

test(`generated Paxos reproduces ${runs.length} Lean runs exactly`, () => {
  for (const r of runs) {
    const cfg = { size: BigInt(r.size), dropPct: BigInt(r.dropPct), timeoutPct: BigInt(r.timeoutPct) };
    const c = simulate(cfg, BigInt(r.seed), BigInt(r.steps));
    const actual = {
      chosen: Cluster_chosen(c), agrees: Cluster_agrees(c), delivered: String(c.delivered),
      dropped: String(c.dropped), inflight: String(c.inflight.length), finalSeed: String(c.seed),
      ballots: c.nodes.map((n) => String(n.ballot.round)),
    };
    const expected = {
      chosen: r.chosen, agrees: r.agrees, delivered: r.delivered, dropped: r.dropped,
      inflight: r.inflight, finalSeed: r.finalSeed, ballots: r.ballots,
    };
    assert.deepEqual(actual, expected, `size ${r.size} seed ${r.seed} steps ${r.steps}`);
  }
});

test("agreement holds on many more seeds than the vectors cover", () => {
  for (let seed = 0n; seed < 500n; seed++) {
    const c = simulate({ size: 5n, dropPct: 20n, timeoutPct: 5n }, seed, 600n);
    assert.ok(Cluster_agrees(c), `seed ${seed}: ${JSON.stringify(Cluster_chosen(c))}`);
  }
});
