// Fixtures.ListGet (`xs[i]?` on a List, once an O(i)
// loop): summary(s, k) for every case of
// tests/vectors/listget.json, computed by Lean with the library functions
// (tests/vectors/ListGet.lean), must equal Lean's result.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { summary } from "./gen/Fixtures/ListGet.ts";

interface Case { s: string; k: string; result: string }
const cases: Case[] = JSON.parse(
  readFileSync(new URL("../vectors/listget.json", import.meta.url), "utf8"));

test(`List lookups agree with Lean on ${cases.length} cases`, () => {
  for (const c of cases) assert.equal(summary(c.s, BigInt(c.k)), c.result, `${c.s} ${c.k}`);
});
