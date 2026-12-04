// Host code may keep the values it passes to generated functions: those are
// never updated in place (Leanto/Own.lean, "The boundary with host code").
// `holdRun` and `holdStep` (Fixtures/Aliasing.lean) push onto and set the
// arrays of the value they get; each call must leave the host's value as it
// was, so two calls on one value give one result.
import { test } from "node:test";
import assert from "node:assert/strict";
import { holdRun, holdStep, type Hold } from "./gen/Fixtures/Aliasing.ts";

const input = (): Hold => ({ log: [1n], tags: ["t"], n: 0n });

test("values the host passes are not updated in place", () => {
  const h = input();
  const a = holdRun(h, 3n);
  const b = holdRun(h, 3n);
  assert.deepEqual(h, input());
  assert.deepEqual(a, b);
  const c = holdStep(a, 9n);
  assert.deepEqual(a, b);
  assert.deepEqual(holdStep(a, 9n), c);
  assert.deepEqual(holdStep(h, 9n), holdStep(input(), 9n));
  assert.deepEqual(h, input());
});
