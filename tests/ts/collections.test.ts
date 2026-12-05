// Std.HashMap and Array library functions (Fixtures/Collections.lean).
// Expected values are Lean's own (`#eval`).
import { test } from "node:test";
import assert from "node:assert/strict";

import {
  allPos, anyBig, bump, bumpCell, cellAt, countOf, hasCell, dropAt, edit, evens, getOr, lastOf, lookup, lookupOr, ofPairs, slice,
  sortByKey, sortDesc, sortStrict, sumAll, sumRange, tally,
} from "./gen/Fixtures/Collections.ts";
import * as rt from "./gen/runtime.ts";

test("HashMap: insert, getD, get? (m[k]?) on a native map", () => {
  assert.equal(countOf(["a", "b", "a", "c", "a"], "a"), 3n);
  assert.equal(countOf(["a", "b"], "z"), 0n);
  assert.equal(lookup(ofPairs([[1n, 10n], [2n, 20n], [1n, 11n]]), 1n), 11n);
  assert.equal(lookup(ofPairs([[1n, 10n]]), 3n), null);
  assert.equal(lookupOr(ofPairs([[1n, 10n]]), 1n), 10n);
  assert.equal(lookupOr(ofPairs([[1n, 10n]]), 2n), 0n);
  // bigint keys compare by value
  assert.equal(tally(["x"]).get("x"), 1n);
  assert.equal(ofPairs([[5n, 1n]]).get(BigInt("5")), 1n);
});

test("HashMap: erase, insertIfNew, modify, alter, size, contains, isEmpty", () => {
  const m = ofPairs([[1n, 1n], [2n, 2n], [3n, 3n], [4n, 4n], [5n, 5n]]);
  assert.deepEqual(edit(m), [4n, [false, 107n]]);
  assert.deepEqual(edit(ofPairs([])), [2n, [false, 90n]]);
  // updates never modify their argument
  assert.equal(m.size, 5);
  assert.equal(m.get(1n), 1n);
});

test("Array functions with start/stop ranges", () => {
  assert.equal(sumRange([1n, 2n, 3n, 4n, 5n], 1n, 3n), 5n);
  assert.equal(sumRange([1n, 2n, 3n, 4n, 5n], 2n, 99n), 12n);
  assert.equal(sumRange([1n, 2n, 3n], 3n, 1n), 0n);
  assert.equal(sumAll([1n, 2n, 3n]), 6n);
  assert.deepEqual([allPos([0n, 1n, 2n], 1n, 3n), allPos([0n, 1n, 2n], 0n, 3n)], [true, false]);
  assert.deepEqual([anyBig([10n, 1n, 2n], 1n, 9n), anyBig([1n, 10n], 0n, 1n), anyBig([1n, 10n], 0n, 2n)],
    [false, false, true]);
  assert.deepEqual(evens([1n, 2n, 3n, 4n, 6n], 1n, 4n), [2n, 4n]);
  assert.deepEqual(slice([1n, 2n, 3n, 4n], 1n, 3n), [2n, 3n]);
  assert.deepEqual(slice([1n, 2n, 3n], 2n, 1n), []);
  assert.deepEqual(slice([1n, 2n, 3n], 1n, 10n), [2n, 3n]);
});

test("Array modify, eraseIdx!, back?, getD", () => {
  assert.deepEqual(bump([1n, 2n], 1n), [1n, 3n]);
  assert.deepEqual(bump([1n, 2n], 5n), [1n, 2n]);
  assert.deepEqual(dropAt([1n, 2n, 3n], 1n), [1n, 3n]);
  // out of range Lean panics and returns `default`
  assert.deepEqual(dropAt([1n, 2n, 3n], 7n), []);
  assert.equal(lastOf([1n, 2n, 3n]), 3n);
  assert.equal(lastOf([]), null);
  assert.deepEqual([getOr([1n], 0n), getOr([1n], 4n)], [1n, 99n]);
});

test("List.mergeSort: stable, and Lean's algorithm for orders that are not total", () => {
  assert.deepEqual(sortDesc([3n, 1n, 4n, 1n, 5n, 9n, 2n, 6n]), [9n, 6n, 5n, 4n, 3n, 2n, 1n, 1n]);
  assert.deepEqual(sortByKey([[2n, "a"], [1n, "b"], [2n, "c"], [1n, "d"]]),
    [[1n, "b"], [1n, "d"], [2n, "a"], [2n, "c"]]);
  assert.deepEqual(sortStrict([[2n, "a"], [1n, "b"], [2n, "c"], [1n, "d"], [2n, "e"]]),
    [[1n, "d"], [1n, "b"], [2n, "e"], [2n, "c"], [2n, "a"]]);
});

// A map keyed by a structure (TS audit #3): host code builds it with
// rt.mapOf, never `new Map` (which compares object keys by identity). The
// expected values are the #guards in Fixtures/Collections.lean.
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
