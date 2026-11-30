// Conformance: every seeded simulation in vectors/billing.json, computed by
// Lean, must come out the same from the generated TypeScript (gen/ts).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { simulate, Run_summary } from "../gen/ts/Billing/Sim.ts";

interface Vector { seed: string; failPct: string; steps: string; summary: string }
const vectors = JSON.parse(readFileSync(new URL("../vectors/billing.json", import.meta.url), "utf8")) as Vector[];

test(`billing: ${vectors.length} simulated runs match Lean`, () => {
  for (const v of vectors) {
    const got = Run_summary(simulate(BigInt(v.seed), BigInt(v.failPct), BigInt(v.steps)));
    assert.equal(got, v.summary, `seed ${v.seed}, ${v.steps} steps`);
  }
});
