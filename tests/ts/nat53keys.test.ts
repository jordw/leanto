// Fixtures.Nat53Keys: maps and sets keyed by Nat53 and Int53 (the ids,
// counts and times docs/guide.md recommends them for). summary(s, k) for
// every case of tests/vectors/nat53keys.json (Lean's results,
// tests/vectors/Nat53Keys.lean) must equal Lean's; and Lean's JSON of a
// Store must decode, encode back to the same text and give the same answers.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { query, summary } from "./gen/Fixtures/Nat53Keys.ts";
import { decodeStore, encodeStore } from "./gen/Fixtures/Nat53Keys.codec.ts";

interface Vectors {
  cases: { s: string; k: string; result: string }[];
  stores: { s: string; json: string }[];
}
const v: Vectors = JSON.parse(readFileSync(new URL("../vectors/nat53keys.json", import.meta.url), "utf8"));

test(`maps keyed by Nat53 agree with Lean on ${v.cases.length} cases`, () => {
  for (const c of v.cases) assert.equal(summary(c.s, Number(c.k)), c.result, `${c.s} ${c.k}`);
});

test("a Store with Nat53 keys round-trips Lean's JSON", () => {
  for (const c of v.stores) {
    const st = decodeStore(JSON.parse(c.json));
    assert.equal(JSON.stringify(encodeStore(st)), c.json);
    const k = Number(c.s);
    assert.equal(query(st, k), summary(c.s, k));
  }
});
