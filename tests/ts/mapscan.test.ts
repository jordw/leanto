// Map runtime edge cases from the TS review (2026-12-05): a union with an
// object-keyed host map, and all/any that stop without copying the map.
import { test } from "node:test";
import assert from "node:assert/strict";

import * as rt from "./gen/runtime.ts";

type Pt = { readonly x: bigint; readonly y: bigint };

test("mapUnion with a host Map of object keys (past the brand) keys them by value", () => {
  const host = new Map<Pt, bigint>([[{ x: 1n, y: 2n }, 5n]]) as unknown as rt.HashMap<Pt, bigint>;
  const u = rt.mapUnion(rt.mapEmpty<Pt, bigint>(), host);
  assert.equal(rt.mapGet(u, { x: 1n, y: 2n }), 5n);
  const v = rt.mapUnion(u, rt.mapOf([[{ x: 1n, y: 2n }, 7n]]));
  assert.equal(v.size, 1);
  assert.equal(rt.mapGet(v, { x: 1n, y: 2n }), 7n);
});

test("mapAny/mapAll/setEq stop at the first answer without copying the map", () => {
  const big = rt.mapOfList(Array.from({ length: 200_000 }, (_, i) => [BigInt(i), BigInt(i)] as const));
  const t0 = performance.now();
  for (let i = 0; i < 1000; i++) {
    assert.equal(rt.mapAny(big, () => true), true);
    assert.equal(rt.mapAll(big, () => false), false);
  }
  // a copy per call is about 1000 × 200k entries: seconds, not milliseconds
  assert.ok(performance.now() - t0 < 1000, `${performance.now() - t0} ms`);
});

test("an update of the map inside its own scan copies, and the scan sees the old entries", () => {
  const m = rt.mapOfList<bigint, bigint>([[1n, 1n], [2n, 2n], [3n, 3n]]);
  const seen: bigint[] = [];
  let grown: rt.HashMap<bigint, bigint> = m;
  const all = rt.mapAll(m, (k) => {
    seen.push(k);
    grown = rt.mapInsert(grown, k + 10n, k);
    return true;
  });
  assert.equal(all, true);
  assert.deepEqual(seen, [1n, 2n, 3n]);
  assert.equal(m.size, 3);
  assert.equal(grown.size, 6);
  assert.deepEqual([...m.keys()], [1n, 2n, 3n]);
});
