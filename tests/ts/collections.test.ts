// Std.HashMap and Array library functions (Fixtures/Collections.lean): the
// maps as host code sees them. Their results are checked in every language
// by Fixtures/Replay/Collections.lean (tests/ts/replay.test.ts).
import { test } from "node:test";
import assert from "node:assert/strict";

import { bumpCell, cellAt, edit, hasCell, ofPairs, tally } from "./gen/Fixtures/Collections.ts";
import * as rt from "./gen/runtime.ts";

test("HashMap: host lookups compare keys by value; updates never modify their argument", () => {
  assert.equal(tally(["x"]).get("x"), 1n);
  assert.equal(ofPairs([[5n, 1n]]).get(BigInt("5")), 1n);
  const m = ofPairs([[1n, 1n], [2n, 2n], [3n, 3n], [4n, 4n], [5n, 5n]]);
  edit(m);
  assert.equal(m.size, 5);
  assert.equal(m.get(1n), 1n);
});

// A map keyed by a structure (TS audit #3): host code builds it with
// rt.mapOf, never `new Map` (which compares object keys by identity).
test("HashMap with structure keys: rt.mapOf, and new Map is refused", () => {
  const m = rt.mapOf([[{ x: 1n, y: 2n }, 5n]]);
  assert.equal(cellAt(m, 1n, 2n), 5n);
  assert.equal(cellAt(m, 2n, 1n), null);
  const k = { x: 1n, y: 2n };
  const b = bumpCell(bumpCell(rt.mapEmpty(), k), { x: 1n, y: 2n });
  assert.ok(hasCell(b, { x: 1n, y: 2n }));
  assert.deepEqual([...b.values()], [2n]);
  // @ts-expect-error a host Map is not an rt.HashMap
  const host: Parameters<typeof cellAt>[0] = new Map([[k, 5n]]);
  assert.throws(() => cellAt(host, 1n, 2n), TypeError);
  assert.throws(() => hasCell(host, k), TypeError);
});
