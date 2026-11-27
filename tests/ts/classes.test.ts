// Type classes (Examples/Classes.lean): dictionaries for user instances and
// generic functions, native code for builtin instances.
import { test } from "node:test";
import assert from "node:assert/strict";

import {
  countEq, countMoney, countNat, hasSku, larger, order, sameAmount, total, totals,
} from "./gen/Examples/Classes.ts";

test("derived BEq on a structure", () => {
  assert.equal(sameAmount({ cents: 5n }, { cents: 5n }), true);
  assert.equal(sameAmount({ cents: 5n }, { cents: 6n }), false);
});

test("generic function with a BEq dictionary", () => {
  assert.equal(countMoney({ cents: 1n }, [{ cents: 1n }, { cents: 2n }, { cents: 1n }]), 2n);
  assert.equal(countNat(3n, [3n, 3n, 4n]), 2n);
  // callers from TypeScript pass the dictionary themselves
  assert.equal(countEq({ beq: (a: string, b: string) => a === b }, "x", ["x", "y", "x"]), 2n);
});

test("builtin instances map to native code", () => {
  assert.equal(total([1n, 2n, 3n]), 6n);
  assert.equal(total([]), 0n);
  assert.deepEqual(totals([1n, 2n]), [6n, [0n, 2n, 4n]]);
  assert.equal(hasSku(["a", "b"], "b"), true);
  assert.equal(hasSku(["a", "b"], "c"), false);
  assert.equal(larger(3n, 7n), 7n);
  assert.deepEqual([order(1n, 2n), order(2n, 2n), order(3n, 2n)], ["lt", "eq", "gt"]);
});
