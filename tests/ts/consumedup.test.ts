// Consuming entry points whose result holds one array in two places, or an
// argument's array beside an updated one (Fixtures/HostStepDup.lean): every
// array the host is handed must be its own, since the next consuming call
// updates the one it is passed in place. The host keeps every array a call
// hands it while it goes on consuming; each must still be Lean's
// (tests/vectors/HostStepDup.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as hd from "./gen/Fixtures/HostStepDup.ts";
import { stepResetConsume, type Log } from "./gen/Fixtures/HostStep.ts";

interface LogJ { log: string[]; count: string }
interface TwoJ { a: string[]; b: string[] }
interface Case {
  events: string[];
  stepDup: LogJ; dups: string[][];
  stepKeep: LogJ; keeps: string[][];
  pair: LogJ; pairs: LogJ[];
  twin: TwoJ; shift: TwoJ;
  carry: LogJ; carried: LogJ; held: LogJ;
}
const cases: Case[] = JSON.parse(readFileSync(new URL("../vectors/hoststepdup.json", import.meta.url), "utf8"));

const nats = (xs: readonly bigint[]) => xs.map(String);
const logJ = (s: Log): LogJ => ({ log: nats(s.log), count: String(s.count) });
const twoJ = (t: hd.Two): TwoJ => ({ a: nats(t.a), b: nats(t.b) });
const init = (): Log => ({ log: [], count: 0n });

test(`arrays a consuming call hands out are the host's own (${cases.length} event sequences)`, () => {
  for (const c of cases) {
    const at = `events ${c.events.join(",")}`;
    let d = init(), k = init(), p = init(), cs = init();
    let tw: hd.Two = { a: [], b: [] }, sh: hd.Two = { a: [], b: [] };
    const dups: (readonly bigint[])[] = [], keeps: (readonly bigint[])[] = [], pairs: Log[] = [];
    // the host's own `t`, which `carryConsume` does not consume
    const held: Log = { log: [1n, 2n], count: 2n };
    for (const e of c.events.map(BigInt)) {
      const [d2, x] = hd.stepDupConsume(d, e);
      d = d2;
      dups.push(x);
      // no `stepKeepConsume`, `shiftConsume`: they consume nothing (the
      // array they update is in the result too)
      const [k2, y] = hd.stepKeep(k, e);
      k = k2;
      keeps.push(y);
      const [p2, q] = hd.pairConsume(p, e);
      p = p2;
      pairs.push(q);
      tw = hd.twinConsume(tw, e);
      sh = hd.shift(sh, e);
      // what a consuming function returns may be consumed in turn
      const [cs2, h] = hd.carryConsume(cs, held, e);
      cs = cs2;
      assert.deepStrictEqual(logJ(stepResetConsume(h, 9n)), c.carried, at);
    }
    assert.deepStrictEqual(logJ(held), c.held, at);
    assert.deepStrictEqual(logJ(cs), c.carry, at);
    assert.deepStrictEqual(logJ(d), c.stepDup, at);
    assert.deepStrictEqual(dups.map(nats), c.dups, at);
    assert.deepStrictEqual(logJ(k), c.stepKeep, at);
    assert.deepStrictEqual(keeps.map(nats), c.keeps, at);
    assert.deepStrictEqual(logJ(p), c.pair, at);
    assert.deepStrictEqual(pairs.map(logJ), c.pairs, at);
    assert.deepStrictEqual(twoJ(tw), c.twin, at);
    assert.deepStrictEqual(twoJ(sh), c.shift, at);
  }
});

test("only functions that consume something get a consuming entry point", () => {
  assert.ok(!("stepKeepConsume" in hd) && !("shiftConsume" in hd));
});

test("no two places of a consuming call's result share an array, nor one with an argument it does not consume", () => {
  const t: Log = { log: [1n], count: 1n };
  const [, u] = hd.carryConsume(init(), t, 1n);
  assert.notEqual(u.log, t.log);
  const [s, xs] = hd.stepDupConsume(init(), 1n);
  assert.notEqual(s.log, xs);
  const [a, b] = hd.pairConsume(init(), 1n);
  assert.notEqual(a.log, b.log);
  const tw = hd.twinConsume({ a: [], b: [] }, 1n);
  assert.notEqual(tw.a, tw.b);
});
