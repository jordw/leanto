// Fixtures/Cases.lean, replayed by name: `run(which, arg)` must give Lean's
// result for every case in tests/vectors/cases.json (deep recursion, Lean's
// string parsers, chained join points), except the recursions deeper than
// the JavaScript call stack. leanto emits recursion as recursion (a self tail
// call is a loop), so those raise `rt.RecursionTooDeepError` naming the entry
// point host code called, `run` (docs/limitations.md, "Recursion depth").
// TOO_DEEP lists the cases that may: the recursions (other than self tail
// calls) 20,000 or more levels deep. Where the stack ends depends on the
// frames' sizes, so each of them gives Lean's result or that error; the
// deepest, 1,000,001 levels of mutual recursion, always raises it. No other
// case may raise it.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { run } from "./gen/Fixtures/Cases.ts";
import * as rt from "./gen/runtime.ts";

interface Case { readonly which: string; readonly arg: string; readonly result: string }
const V = JSON.parse(readFileSync(new URL("../vectors/cases.json", import.meta.url), "utf8")) as Case[];

const TOO_DEEP: readonly string[] = [
  "deep.sumList(20000)",
  "deep.doubleAll(20000)",
  "deep.maxList(20000)",
  "deep.alternate(20000)",
  "deep.evens(20000)",
  "deep.addDigits(20000)",
  "deep.triangle(20000)",
  "deep.isort(20000)",
  "deep.joinWith(20000)",
  "rec.left(100000)",
  "rec.right(100000)",
  "rec.zigzag(100000)",
  "rec.sumTo(100000)",
  "rec.leftSum(100000)",
  "rec.cmds(100000)",
  "rec.evenSum(100000)",
  "rec.evenOdd(1000000)",
  "rec.evenOdd(1000001)",
  "trees.even(50000)",
  "trees.chain(100000)",
];

test(`${V.length} named cases reproduce Lean, or raise the leanto error past the stack`, () => {
  const deep: string[] = [];
  for (const c of V) {
    const key = `${c.which}(${c.arg})`;
    let got: string;
    try {
      got = run(c.which, c.arg);
    } catch (e) {
      if (!(e instanceof rt.RecursionTooDeepError)) throw e;
      assert.equal(e.fn, "run", key);
      assert.ok(e.message.startsWith("leanto: recursion too deep in run (stack limit of JavaScript"), e.message);
      deep.push(key);
      continue;
    }
    assert.equal(got, c.result, key);
  }
  for (const k of deep) assert.ok(TOO_DEEP.includes(k), `${k} raised RecursionTooDeepError`);
  assert.ok(deep.includes("rec.evenOdd(1000001)"), "1,000,001 levels raise RecursionTooDeepError");
});
