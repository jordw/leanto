// Arrays held in HashMap values (Fixtures/MapValues.lean): host code steps
// a map of rooms one event at a time and keeps what each call hands out (a
// room's old log, the old map); every value must stay as Lean says while
// later calls run (tests/vectors/MapValues.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as mv from "./gen/Fixtures/MapValues.ts";

type Dump = [string, string[]][];
interface Case {
  events: string[][];
  rooms: Dump; n: string;
  peek: Dump; peeks: string[][];
  keep: Dump; keeps: Dump[];
}
const cases: Case[] = JSON.parse(readFileSync(new URL("../vectors/mapvalues.json", import.meta.url), "utf8"));

const dumpJ = (d: ReadonlyArray<readonly [bigint, readonly bigint[]]>): Dump => d.map(([k, xs]) => [String(k), xs.map(String)]);

test(`rooms in a map, stepped from host code, are Lean's (${cases.length} event sequences)`, () => {
  for (const c of cases) {
    const at = JSON.stringify(c.events);
    const evs = c.events.map((e) => { const [t, k, j, x] = e.map(BigInt); return mv.mkEv(t!, k!, j!, x!); });
    let s = mv.init();
    for (const e of evs) s = mv.step(s, e);
    assert.deepStrictEqual(dumpJ(mv.dump(s)), c.rooms, at);
    assert.equal(String(s.n), c.n, at);
    assert.deepStrictEqual(dumpJ(mv.dump(mv.run(mv.init(), evs))), c.rooms, at);
    const books = c.events.filter((e) => e[0] === "0").map((e) => [BigInt(e[1]!), BigInt(e[3]!)] as const);
    let p = mv.init(), q = mv.init();
    const peeks: (readonly bigint[])[] = [], keeps: mv.State["rooms"][] = [];
    for (const [k, x] of books) {
      const [p2, l] = mv.bookPeek(p, k, x);
      p = p2;
      peeks.push(l);
      const [q2, m] = mv.bookKeep(q, k, x);
      q = q2;
      keeps.push(m);
    }
    assert.deepStrictEqual(dumpJ(mv.dump(p)), c.peek, at);
    assert.deepStrictEqual(peeks.map((l) => l.map(String)), c.peeks, at);
    assert.deepStrictEqual(dumpJ(mv.dump(q)), c.keep, at);
    assert.deepStrictEqual(keeps.map((m) => dumpJ(mv.dumpMap(m))), c.keeps, at);
  }
});
