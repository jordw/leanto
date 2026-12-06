// Fixtures.Batch14 (v0.4 plan item 14: HashMap.alter/modify, lambdas in an
// array literal and returning lambdas, recursion through Option.map, fun (k, _),
// subscripted locals, a field named out, a constructor named like its type):
// summary(s, k) for every case of tests/vectors/batch14.json (Lean's results,
// tests/vectors/Batch14.lean) must equal Lean's.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import * as rt from "./gen/runtime.ts";
import { nestedTotal, summary } from "./gen/Fixtures/Batch14.ts";

interface Case { s: string; k: string; result: string }
const v: { cases: Case[]; nested: string } = JSON.parse(
  readFileSync(new URL("../vectors/batch14.json", import.meta.url), "utf8"));

const cases = v.cases;

test(`Batch14 agrees with Lean on ${cases.length} cases`, () => {
  for (const c of cases) assert.equal(summary(c.s, BigInt(c.k)), c.result, `${c.s} ${c.k}`);
});

// Numbers nested in lists and options (the entry checks, TS audit #15): an
// `Option Nat` is checked by default, the numbers inside a list (of options,
// or in an option) with setArgChecks("deep").
test("numbers nested in lists and options are checked on entry", () => {
  const n = (x: number): bigint => x as unknown as bigint;
  assert.equal(String(nestedTotal([1n, null, 2n], [3n, 4n], 5n)), v.nested);
  assert.throws(() => nestedTotal([], null, -5n), { name: "RangeError", message: /leanto: d: expected a natural number, got -5/ });
  assert.throws(() => nestedTotal([], null, n(5)), { name: "TypeError", message: /leanto: d: expected a Nat \(a bigint\), got 5 \(a number\)/ });
  assert.throws(() => nestedTotal([], null, undefined as unknown as bigint | null), TypeError);
  rt.setArgChecks("deep");
  try {
    assert.equal(String(nestedTotal([1n, null, 2n], [3n, 4n], 5n)), v.nested);
    assert.throws(() => nestedTotal([1n, null, -2n], null, null), { name: "RangeError", message: /xs\[2\]/ });
    assert.throws(() => nestedTotal([1n, n(2)], null, null), { name: "TypeError", message: /xs\[1\]/ });
    assert.throws(() => nestedTotal([], [3n, -4n], null), { name: "RangeError", message: /o\[1\]/ });
    assert.throws(() => nestedTotal([], [n(3)], null), { name: "TypeError", message: /o\[0\]/ });
  } finally {
    rt.setArgChecks("shallow");
  }
});
