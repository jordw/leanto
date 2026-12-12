// Type classes (Fixtures/Classes.lean): host code passes a dictionary of its
// own to a generic function. The functions' results on Lean values are
// Lean's, replayed in every language (Fixtures/Replay/Classes.lean).
import { test } from "node:test";
import assert from "node:assert/strict";

import { countEq } from "./gen/Fixtures/Classes.ts";

test("host code passes the BEq dictionary itself", () => {
  assert.equal(countEq({ beq: (a: string, b: string) => a === b }, "x", ["x", "y", "x"]), 2n);
});
