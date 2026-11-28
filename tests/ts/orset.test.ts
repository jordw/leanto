// Observed-remove set (Examples/ORSet.lean): replicas, their operations and
// merges are generated from Lean. Every run must end with the replica states
// Lean computed (tests/vectors/orset.json, from tests/vectors/ORSet.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { type Op, State_contains, State_elements, run } from "./gen/Examples/ORSet.ts";

type OpJson =
  | { op: "add" | "remove"; replica: string; elem: string }
  | { op: "merge"; dst: string; src: string };
interface ReplicaJson { elements: string[]; clock: string; adds: string; removed: string }
interface Run { n: string; ops: OpJson[]; replicas: ReplicaJson[] }

const runs: Run[] = JSON.parse(
  readFileSync(new URL("../vectors/orset.json", import.meta.url), "utf8"));

const op = (o: OpJson): Op => o.op === "merge"
  ? { tag: "merge", dst: BigInt(o.dst), src: BigInt(o.src) }
  : { tag: o.op, replica: BigInt(o.replica), elem: o.elem };

test(`generated OR-Set reproduces ${runs.length} Lean runs`, () => {
  let ops = 0;
  for (const [k, r] of runs.entries()) {
    ops += r.ops.length;
    const rs = run(BigInt(r.n), r.ops.map(op));
    const actual = rs.map((x) => ({
      elements: [...State_elements(x.state).keys()].sort(), clock: String(x.clock),
      adds: String(x.state.adds.size), removed: String(x.state.removed.size),
    }));
    const expected = r.replicas.map((x) => ({ ...x, elements: [...x.elements].sort() }));
    assert.deepEqual(actual, expected, `run ${k}`);
    for (const [i, x] of rs.entries()) {
      for (const e of ["a", "b", "c", "d", "", "é", "𝄞"]) {
        assert.equal(State_contains(x.state, e), r.replicas[i]!.elements.includes(e), `run ${k} replica ${i} ${e}`);
      }
    }
  }
  assert.equal(runs.length, 120);
  assert.ok(ops > 2000);
});
