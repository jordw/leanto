// Fixtures.ArrayFind (Array.find?, findSome?, findRev?, findSomeRev?, once
// rejected as "types as values"): summary(s, k) for every case of
// tests/vectors/arrayfind.json, computed by Lean with the library functions
// (tests/vectors/ArrayFind.lean), must equal Lean's result.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { summary } from "./gen/Fixtures/ArrayFind.ts";

interface Case { s: string; k: string; result: string }
const cases: Case[] = JSON.parse(
  readFileSync(new URL("../vectors/arrayfind.json", import.meta.url), "utf8"));

test(`Array searches agree with Lean on ${cases.length} cases`, () => {
  for (const c of cases) assert.equal(summary(c.s, BigInt(c.k)), c.result, `${c.s} ${c.k}`);
});
