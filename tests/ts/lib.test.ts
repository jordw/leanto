// Library coverage (Examples/Lib.lean): native mappings and library
// functions translated from their Lean definitions.
import { test } from "node:test";
import assert from "node:assert/strict";

import {
  addOneTo, allPaid, centsOf, doubled, firstId, label, lastCents, pairSums, split, three,
  unpaidTotal, type Order,
} from "./gen/Examples/Lib.ts";
import { lastOr, pairProducts } from "./gen/Examples/Spike.ts";

const orders: Order[] = [
  { id: "a", cents: 100n, paid: true },
  { id: "b", cents: 250n, paid: false },
  { id: "c", cents: 40n, paid: false },
];

test("filter, fold, all, isEmpty", () => {
  assert.equal(unpaidTotal(orders), 290n);
  assert.equal(allPaid(orders), false);
  assert.equal(allPaid([]), false);
  assert.equal(allPaid([orders[0]!]), true);
});

test("find?, head?, Option.map, getD", () => {
  assert.equal(centsOf(orders, "b"), 250n);
  assert.equal(centsOf(orders, "zz"), 0n);
  assert.equal(firstId(orders), "a");
  assert.equal(firstId([]), "none");
});

test("getLast?, Option.bind (translated), zipWith, partition, toString", () => {
  assert.equal(lastCents(orders), null);
  assert.equal(lastCents([orders[0]!]), 100n);
  assert.equal(lastCents([]), null);
  assert.deepEqual(pairSums([1n, 2n, 3n], [10n, 20n]), [11n, 22n]);
  assert.deepEqual(split(orders), [[orders[0]], [orders[1], orders[2]]]);
  assert.equal(label(42n), "#42");
});

test("cursor offsets: a tail of a tail", () => {
  assert.equal(pairProducts([1n, 2n, 3n, 4n, 5n], 0n), 14n);
  assert.equal(lastOr(9n, []), 9n);
  assert.equal(lastOr(9n, [1n, 2n, 3n]), 3n);
  const big = Array.from({ length: 1_000_000 }, (_, i) => BigInt(i));
  assert.equal(lastOr(0n, big), 999_999n);
});

test("partial application and functions returning functions", () => {
  assert.deepEqual(doubled([1n, 2n]), [2n, 4n]);
  assert.deepEqual(addOneTo([1n, 2n]), [2n, 3n]);
  assert.equal(three(), 3n);
});
