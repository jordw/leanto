// `acc ++ [x]` in a loop (Fixtures/Updates.lean) must use the host's append:
// through Lean's own `List.appendTR` it rebuilt the list on every step, and
// 2,000 appends took 8 seconds. Appending to an immutable array copies it, so
// this stays quadratic, with a small constant: 3,000 appends take
// milliseconds. The bound is loose for slow CI machines.
import { test } from "node:test";
import assert from "node:assert/strict";
import { appendAll } from "./gen/Fixtures/Updates.ts";

test("appending one element at a time uses the host's append", () => {
  const t = performance.now();
  assert.equal(appendAll(3000n), 3000n);
  const took = performance.now() - t;
  assert.ok(took < 3000, `appendAll(3000) took ${took.toFixed(0)} ms`);
});
