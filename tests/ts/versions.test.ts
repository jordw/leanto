// Map versions (PMap in the runtime) that the host keeps while it goes on
// updating the map (TS audit #5). Every update used to leave the previous
// version a note to undo it, and the oldest version reached them all: a kept
// version cost O(updates) in memory and on its first read (+36 MB per 100,000
// updates of a 10-key map). The line is now cut every 2n + 16 updates, so a
// kept version costs O(n). Expected values are the maps' own entries, read
// before the updates; the bounds are loose for slow CI machines.
import { test } from "node:test";
import assert from "node:assert/strict";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";
import * as rt from "./gen/runtime.ts";

setFlagsFromString("--expose-gc");
const gc = runInNewContext("gc") as () => void;

const entries = (m: ReadonlyMap<bigint, bigint>) => [...m].sort((a, b) => (a[0] < b[0] ? -1 : 1));

function bump(m: ReadonlyMap<bigint, bigint>, k: bigint): ReadonlyMap<bigint, bigint> {
  return rt.mapInsert(m, k, rt.mapGetD(m, k, 0n) + 1n);
}

test("a kept version of a map does not keep the updates made after it", () => {
  let m: ReadonlyMap<bigint, bigint> = rt.mapEmpty();
  for (let k = 0n; k < 10n; k++) m = bump(m, k);
  const kept = m;
  const before = entries(kept);
  gc();
  const h0 = process.memoryUsage().heapUsed;
  for (let i = 0; i < 200_000; i++) m = bump(m, BigInt(i % 10));
  gc();
  const grew = process.memoryUsage().heapUsed - h0;
  // was +72 MB
  assert.ok(grew < 8e6, `heap grew ${(grew / 1e6).toFixed(1)} MB with one old version kept`);
  const t = performance.now();
  assert.deepEqual(entries(kept), before);
  const took = performance.now() - t;
  assert.ok(took < 50, `first read of the kept version took ${took.toFixed(1)} ms`);
  assert.equal(m.get(3n), 20_001n);
});

test("every version kept still reads its own entries", () => {
  // inserts, overwrites and erases on a map that grows and shrinks, so the
  // line is cut at many sizes; every version and its entries kept
  let m: ReadonlyMap<bigint, bigint> = rt.mapEmpty();
  const versions: [ReadonlyMap<bigint, bigint>, [bigint, bigint][]][] = [];
  for (let i = 0; i < 3000; i++) {
    const k = BigInt((i * 7) % 53);
    m = i % 5 === 4 ? rt.mapErase(m, k) : rt.mapInsert(m, k, BigInt(i));
    versions.push([m, entries(m)]);
  }
  // read newest first, then oldest first: both orders rebuild through notes
  for (let i = versions.length - 1; i >= versions.length / 2; i--) assert.deepEqual(entries(versions[i]![0]), versions[i]![1]);
  for (let i = 0; i < versions.length / 2; i++) assert.deepEqual(entries(versions[i]![0]), versions[i]![1]);
});
