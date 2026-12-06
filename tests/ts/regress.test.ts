// Regressions found by the VERINA corpus and by code reviews
// (Fixtures/Regress.lean): what a host sees beyond the results, which
// Fixtures/Replay/Regress.lean checks in every language (tests/ts/replay.test.ts).
import { test } from "node:test";
import assert from "node:assert/strict";

import { bangArr, bangList, eraseBang, lineTotal, setBang } from "./gen/Fixtures/Regress.ts";

/** What `f` prints with `console.error`, and its result. */
function withStderr<A>(f: () => A): [A, string[]] {
  const out: string[] = [];
  const orig = console.error;
  console.error = (m: unknown) => { out.push(String(m)); };
  try {
    return [f(), out];
  } finally {
    console.error = orig;
  }
}

test("the ! accessors print Lean's panic message out of range", () => {
  assert.deepEqual(withStderr(() => [bangList([1n, 2n], 5n), bangArr([1n, 2n], 5n), eraseBang([1n, 2n], 5n), setBang([1n, 2n], 5n)])[1],
    ["PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"]);
  assert.deepEqual(withStderr(() => [bangList([1n, 2n], 1n), bangArr([1n, 2n], 0n), eraseBang([1n, 2n], 0n), setBang([1n, 2n], 1n)])[1],
    []);
});

test("a @[leanto] function checks its Nat and UIntN arguments, and its structure argument's fields", () => {
  const ok = { unitCents: 1000n, qty: 2n, code: 1n };
  assert.equal(lineTotal(ok, 500n, 2n), 1503n);
  const bad = (f: () => unknown, re: RegExp) => assert.throws(f, (e: unknown) => e instanceof RangeError && re.test(e.message));
  // was 2500n + …: a negative discount broke total ≤ subtotal
  bad(() => lineTotal(ok, -500n, 2n), /^leanto: discount: expected a natural number, got -500$/);
  bad(() => lineTotal({ ...ok, qty: -3n }, 0n, 0n), /^leanto: l\.qty: expected a natural number/);
  bad(() => lineTotal({ ...ok, code: 256n }, 0n, 0n), /^leanto: l\.code: 256 is out of range for UInt8$/);
  bad(() => lineTotal(ok, 0n, 65536n), /^leanto: fee: 65536 is out of range for UInt16$/);
  bad(() => lineTotal(ok, 0n, -1n), /^leanto: fee: -1 is out of range for UInt16$/);
});
