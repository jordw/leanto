// Exported generic functions take only non-nullable type arguments (TS
// audit #12): a nullable one would change what `Option` means inside
// (`lastOf<bigint | null>([null])` would answer `null` for Lean's
// `some none`). Fixtures/Collide.lean `twoParams`, `mkBox`.
import { test } from "node:test";
import assert from "node:assert/strict";

import { mkBox, twoParams } from "./gen/Fixtures/Collide.ts";

test("generic exports reject nullable type arguments at compile time", () => {
  assert.equal(twoParams("x", 1n), "x");
  assert.equal(mkBox(5n, 2n).item, 5n);
  // @ts-expect-error `null` is not a type argument generic code can take
  assert.equal(twoParams<string | null, bigint>(null, 1n), null);
  // @ts-expect-error nor is `undefined` (Lean's `Unit`)
  assert.equal(mkBox<undefined>(undefined, 2n).item, undefined);
});
