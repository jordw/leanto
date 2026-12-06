// Consuming entry points (`stepConsume`, Leanto/Own.lean "The boundary with
// host code"; TS audit #10): host code drives a state machine one event at a
// time, `s = stepConsume(s, e)`, and the state's arrays are updated in place.
// Every final state must be Lean's (tests/vectors/HostStep.lean), through
// the consuming and the plain functions alike, and a plain call must leave
// its argument as it was. The development checks: consume-dev.test.ts.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as hs from "./gen/Fixtures/HostStep.ts";

interface LogJ { log: string[]; count: string }
interface Case {
  events: string[];
  step: LogJ; stepOut: LogJ; outs: string[]; stepReset: LogJ; pushEvent: string[];
  stepOuter: { inner: LogJ; name: string; seen: string[] };
  total: string;
}
const cases: Case[] = JSON.parse(readFileSync(new URL("../vectors/hoststep.json", import.meta.url), "utf8"));

const logJ = (s: hs.Log): LogJ => ({ log: s.log.map(String), count: String(s.count) });
const init = (): hs.Log => ({ log: [], count: 0n });

test(`consuming entry points give Lean's states (${cases.length} event sequences)`, () => {
  for (const c of cases) {
    const es = c.events.map(BigInt);
    let s = init(), t = init(), r = init(), xs: readonly bigint[] = [];
    let o: hs.Outer = { inner: init(), name: "o", seen: [] };
    const outs: bigint[] = [];
    for (const e of es) {
      s = hs.stepConsume(s, e);
      const [t2, x] = hs.stepOutConsume(t, e);
      t = t2;
      outs.push(x);
      r = hs.stepResetConsume(r, e);
      xs = hs.pushEventConsume(xs, e);
      o = hs.stepOuterConsume(o, e);
    }
    const at = `events ${c.events.join(",")}`;
    assert.deepStrictEqual(logJ(s), c.step, at);
    assert.deepStrictEqual(logJ(t), c.stepOut, at);
    assert.deepStrictEqual(outs.map(String), c.outs, at);
    assert.deepStrictEqual(logJ(r), c.stepReset, at);
    assert.deepStrictEqual(xs.map(String), c.pushEvent, at);
    assert.deepStrictEqual({ inner: logJ(o.inner), name: o.name, seen: o.seen.map(String) }, c.stepOuter, at);
    assert.equal(String(hs.total(s)), c.total, at);
  }
});

test("plain functions give Lean's states and leave their arguments as they were", () => {
  for (const c of cases) {
    const es = c.events.map(BigInt);
    let s = init(), r = init();
    const kept: [hs.Log, LogJ][] = [];
    for (const e of es) {
      kept.push([s, logJ(s)], [r, logJ(r)]);
      s = hs.step(s, e);
      r = hs.stepReset(r, e);
    }
    assert.deepStrictEqual(logJ(s), c.step);
    assert.deepStrictEqual(logJ(r), c.stepReset);
    for (const [v, j] of kept) assert.deepStrictEqual(logJ(v), j);
  }
});

test("a constant array put in a state is copied before a consuming call updates it", () => {
  // `stepReset` puts the constant `seed` in the log on 0; the next
  // consuming calls update that log in place, which must not change `seed`
  const lean = cases.find((c) => c.events.join(",") === "0")!.stepReset;
  let r = hs.stepResetConsume(init(), 0n);
  for (const e of [1n, 2n, 3n]) r = hs.stepResetConsume(r, e);
  assert.deepStrictEqual(logJ(hs.stepReset(init(), 0n)), lean);
  assert.deepStrictEqual(logJ(hs.stepResetConsume(init(), 0n)), lean);
});

test("only functions that would update an argument in place get one", () => {
  assert.equal(typeof hs.stepConsume, "function");
  assert.ok(!("totalConsume" in hs));
});
