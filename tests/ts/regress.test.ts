// Regressions found by the VERINA corpus (Fixtures/Regress.lean,
// corpus/REPORT.md). Expected values are Lean's own (`#eval`).
import { test } from "node:test";
import assert from "node:assert/strict";

import {
  bumpA, caseParams, cell, CountBelow, countBelow, differ, doubles, firstOdd, fooBoth, foo_, foo_2, isOdd,
  isPow2, isSublist, labelOf, mkItem, narrow, negNeg, negNegLit, notBelow, payload, row, sameList, sameNested,
  samePts, setCell, SquareRoot, utf8Sum, utf8Size, widths, foldU16,
  swatches, decKeys, doubledHas, bigElem,
  powE, shlE, shrE, litPow, litShl, litShr, charE, listGetD, listSet, listErase, listTake, listDrop, arrGetD, arrSet, arrTake, arrModify, u8E, u16E, u32E, u64E, sum7, consAll, pairAll, succAll,
  bangList, bangArr, eraseBang, setBang, collideAll, liveTag, appendLoop, lineTotal,
} from "./gen/Fixtures/Regress.ts";
import { viaParent } from "./gen/Fixtures/Regress/Child.ts";

test("Decidable is a Bool: ≠, ¬, decide (≠)", () => {
  assert.deepEqual([isOdd(3n), isOdd(-3n), isOdd(4n), isOdd(0n)], [true, true, false, false]);
  assert.deepEqual([notBelow(1n, 2n), notBelow(2n, 2n), notBelow(3n, 2n)], [false, true, true]);
  assert.deepEqual([differ("a", "b"), differ("a", "a")], [true, false]);
  assert.deepEqual([16n, 8n, 6n, 1n, 0n, -4n].map(isPow2), [true, true, false, true, false, false]);
  assert.deepEqual([firstOdd([2n, 4n, -3n, 5n]), firstOdd([2n, 4n]), firstOdd([])], [2n, null, null]);
});

test("= on lists (instDecidableEqList), of structures and of lists", () => {
  assert.deepEqual(
    [sameList([1n, 2n], [1n, 2n]), sameList([1n, 2n], [1n, 3n]), sameList([], []), sameList([1n], []),
      sameList([1n, 2n], [1n])],
    [true, false, true, false, false]);
  assert.deepEqual(
    [samePts([{ x: 1n, y: -1n }, { x: 2n, y: 2n }], [{ x: 1n, y: -1n }, { x: 2n, y: 2n }]),
      samePts([{ x: 1n, y: -1n }], [{ x: 1n, y: 1n }]), samePts([], [{ x: 0n, y: 0n }])],
    [true, false, false]);
  assert.deepEqual(
    [sameNested([[1n], [2n, 3n]], [[1n], [2n, 3n]]), sameNested([[1n], [2n, 3n]], [[1n], [2n]]),
      sameNested([[]], [[]])],
    [true, false, true]);
  const main = [3n, 1n, 2n, 4n];
  assert.deepEqual(
    [isSublist([1n, 2n], main), isSublist([2n, 3n], main), isSublist([3n, 1n], main), isSublist([4n], main),
      isSublist([5n], main), isSublist([], []), isSublist([1n, 2n, 3n], [1n, 2n])],
    [true, false, true, true, false, true, false]);
});

test("names that differ only in case", () => {
  assert.deepEqual([CountBelow([1n, 2n, 3n, 4n, 5n], 3n), CountBelow([], 10n), CountBelow([-1n, 0n, 1n], 0n)],
    [2n, 0n, 1n]);
  assert.equal(countBelow([1n, 2n, 3n, 4n, 5n], 3n), 2n);
  assert.deepEqual([16n, 26n, 0n, 1n, 15n, 99n].map(SquareRoot), [4n, 5n, 0n, 1n, 3n, 9n]);
  assert.equal(caseParams(1n, 2n), 12n);
});

test("xs[i]! on arrays of arrays (the default is an empty array)", () => {
  assert.deepEqual(setCell([[1n, 2n], [3n, 4n]], 1n, 0n, 9n), [[1n, 2n], [9n, 4n]]);
  assert.deepEqual(setCell([[1n, 2n], [3n, 4n]], 5n, 0n, 9n), [[1n, 2n], [3n, 4n]]);
  assert.deepEqual([cell([[1n, 2n], [3n, 4n]], 1n, 1n), cell([[1n, 2n], [3n, 4n]], 2n, 0n),
    cell([[1n, 2n], [3n, 4n]], 0n, 7n)], [4n, 0n, 0n]);
  assert.deepEqual([row([[1n, -2n], [3n]], 0n), row([[1n, -2n], [3n]], 1n), row([[1n, -2n], [3n]], 2n)],
    [[1n, -2n], [3n], []]);
});

// Found by a code review; the values are checked by `#guard` in Fixtures/Regress.lean.
test("unary minus on a negation is not a pre-decrement", () => {
  assert.deepEqual([negNeg(5n), negNeg(-2n), negNegLit(2n)], [5n, -2n, 6n]);
});

test("a match on Int's constructors binds a Nat", () => {
  assert.deepEqual([payload(0n), payload(4n), payload(-1n), payload(-5n)], [1n, 5n, 0n, 8n]);
});

test("a narrower structure built from a wider one has only its own fields", () => {
  assert.deepEqual(narrow({ a: 1n, b: 2n, c: 3n }), { a: 1n, b: 2n });
  assert.deepEqual(bumpA({ a: 1n, b: 2n, c: 3n }), { a: 2n, b: 2n, c: 3n });
});

test("a union field named tag is not the discriminant", () => {
  assert.deepEqual([labelOf(mkItem("x")), labelOf({ tag: "blank" })], ["x1", "?"]);
});

test("foo? and foo_ are distinct functions", () => {
  assert.deepEqual([foo_(3n), foo_2(3n), fooBoth(3n), doubles(1n, 2n)], [4n, 6n, 406n, 12n]);
});

test("UTF-8 bytes (ByteArray) and UInt width conversions", () => {
  assert.deepEqual([utf8Sum("aé€𝄞"), utf8Size("aé€𝄞"), utf8Size("")], [1676n, 10n, 0n]);
  assert.deepEqual(widths(0xFFFF_FF01n), [1n, 0x2_FFFF_FD03n]);
  assert.equal(foldU16([200n, 255n, 1n]), 15427n);
});

test("keys with a derived BEq; host-order lists as a haystack (review 2026-11-29)", () => {
  assert.deepEqual([swatches([0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n]), swatches([]), decKeys([0n, 1n, 2n, 3n, 4n, 5n, 6n])],
    [6n, 0n, 6n]);
  assert.deepEqual([doubledHas([1n, 2n, 3n], 4n), doubledHas([1n, 2n, 3n], 3n), bigElem([1n, 5n], 5n), bigElem([1n, 5n], 1n)],
    [true, false, true, false]);
});

test("a module under a module with its own file", () => {
  assert.equal(viaParent(3n), "p406");
});

test("huge Nat exponents, shifts, indices and code points", () => {
  const big = 2n ** 64n;
  assert.deepEqual([powE(1n, big), powE(0n, big), powE(2n, 10n), powE(0n, 0n)], [1n, 0n, 1024n, 1n]);
  assert.deepEqual([shlE(0n, big), shlE(3n, 4n), shrE(5n, big), shrE(5n, 2n ** 31n), shrE(2n ** 70n, 64n)], [0n, 48n, 0n, 0n, 64n]);
  assert.deepEqual([litPow(1n), litPow(0n), litShl(0n), litShr(2n ** 40n)], [1n, 0n, 0n, 0n]);
  assert.deepEqual([charE(2n ** 32n + 65n), charE(65n), charE(0xD800n), charE(0x10FFFFn), charE(big + 0x41n)],
    [0n, 65n, 0n, 0x10FFFFn, 0n]);
  for (const i of [big, 2n ** 32n + 1n]) {
    assert.deepEqual([listGetD([1n, 2n, 3n], i), listSet([1n, 2n, 3n], i), listErase([1n, 2n, 3n], i), listTake([1n, 2n, 3n], i),
      listDrop([1n, 2n, 3n], i)], [7n, [1n, 2n, 3n], [1n, 2n, 3n], [1n, 2n, 3n], []]);
    assert.deepEqual([arrGetD([1n, 2n, 3n], i), arrSet([1n, 2n, 3n], i), arrTake([1n, 2n, 3n], i), arrModify([1n, 2n, 3n], i)],
      [7n, [1n, 2n, 3n], [1n, 2n, 3n], [1n, 2n, 3n]]);
  }
  assert.deepEqual([listGetD([1n, 2n, 3n], 1n), listSet([1n, 2n, 3n], 1n), listErase([1n, 2n, 3n], 1n), listTake([1n, 2n, 3n], 1n),
    listDrop([1n, 2n, 3n], 1n), arrModify([1n, 2n, 3n], 1n)], [2n, [1n, 9n, 3n], [1n, 3n], [1n], [2n, 3n], [1n, 3n, 3n]]);
  const u = 18446744078004584707n;
  assert.deepEqual([u8E(u), u16E(u), u32E(u), u64E(u)], [3n, 259n, 65795n, 4295033091n]);
});

test("a function of seven arguments as a value", () => {
  assert.equal(sum7(2n), 49n);
});

test("builtin constructors as functions", () => {
  assert.deepEqual([consAll([[], [1n]]), pairAll([2n, 3n]), succAll([0n, 4n])], [[[0n], [0n, 1n]], [[1n, 2n], [1n, 3n]], [1n, 5n]]);
});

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
  assert.deepEqual(withStderr(() => [bangList([1n, 2n], 5n), bangArr([1n, 2n], 5n), eraseBang([1n, 2n], 5n), setBang([1n, 2n], 5n)]),
    [[0n, 0n, [], [1n, 2n]], ["PANIC at List.get!Internal Init.GetElem:333:18: invalid index", "Error: index out of bounds", "PANIC at Array.eraseIdx! Init.Data.Array.Basic:1874:47: invalid index", "Error: index out of bounds"]]);
  assert.deepEqual(withStderr(() => [bangList([1n, 2n], 1n), bangArr([1n, 2n], 0n), eraseBang([1n, 2n], 0n), setBang([1n, 2n], 1n)]),
    [[2n, 1n, [2n], [1n, 9n]], []]);
});

test("types and constructors whose names collide after renaming", () => {
  assert.equal(collideAll(2n), 36n);
});

test("&& inside a lambda argument; ++ in a do-block", () => {
  assert.deepEqual([liveTag([["a", 1n], ["b", 2n]], [["a", 1n]], "a"), liveTag([["a", 1n], ["a", 2n]], [["a", 1n]], "a")], [false, true]);
  assert.deepEqual(appendLoop([[1n], [], [2n, 3n]]), [1n, 2n, 3n]);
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
