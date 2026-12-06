// Fixtures.NestedFold: lists built by `::` in folds and loops nested in one
// another (Leanto/InPlace.lean). checkAt(w, n) for every case of
// tests/vectors/nestedfold.json (Lean's results,
// tests/vectors/NestedFold.lean) must equal Lean's.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { checkAt } from "./gen/Fixtures/NestedFold.ts";

interface Vectors {
  cases: { w: string; n: string; result: string }[];
}
const v: Vectors = JSON.parse(readFileSync(new URL("../vectors/nestedfold.json", import.meta.url), "utf8"));

test(`nested folds agree with Lean on ${v.cases.length} cases`, () => {
  assert.ok(v.cases.length > 0);
  for (const c of v.cases) assert.equal(checkAt(c.w, Number(c.n)), c.result, `${c.w} ${c.n}`);
});
