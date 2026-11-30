// Fixtures/Cases.lean, replayed by name: `run(which, arg)` must give Lean's
// result for every case in tests/vectors/cases.json (deep recursion, Lean's
// string parsers, chained join points).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { run } from "./gen/Fixtures/Cases.ts";

interface Case { readonly which: string; readonly arg: string; readonly result: string }
const V = JSON.parse(readFileSync(new URL("../vectors/cases.json", import.meta.url), "utf8")) as Case[];

test(`${V.length} named cases reproduce Lean`, () => {
  for (const c of V) assert.equal(run(c.which, c.arg), c.result, `${c.which}(${JSON.stringify(c.arg)})`);
});
