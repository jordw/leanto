// Host tools on maps from generated code (TS audit #6): a map keeps its
// entries in private fields, so `assert.deepStrictEqual` used to call any two
// maps equal and `structuredClone`/`JSON.stringify` gave `{}`. Each map now
// has an own `contents` property (runtime.ts `contentsView`) that these tools
// read. Lean's equality of two maps is `rt.mapEquals` (hostmaps.test.ts), the
// oracle here: deepStrictEqual must agree with it on every pair, including
// old versions of a map updated since (whose entries are notes of how to
// undo the later updates) and maps nested in structures and arrays.
import { test } from "node:test";
import assert from "node:assert/strict";
import { isDeepStrictEqual } from "node:util";
import * as rt from "./gen/runtime.ts";
import { bumpCell, ofPairs, tally } from "./gen/Fixtures/Collections.ts";

function looseEqual(a: unknown, b: unknown): boolean {
  try {
    assert.deepEqual(a, b);
    return true;
  } catch {
    return false;
  }
}

/** Maps of one type with equal and different contents, some of them old
versions (`m` after `bumpCell(m, …)` has made a newer one from it). */
function cellMaps(): rt.HashMap<{ x: bigint; y: bigint }, bigint>[] {
  const c1 = { x: 1n, y: 2n }, c2 = { x: 2n, y: 1n };
  const e = rt.mapOf<{ x: bigint; y: bigint }, bigint>([]);
  const a1 = bumpCell(e, c1); // {c1: 1}, made old by a2
  const a2 = bumpCell(a1, c1); // {c1: 2}, made old by a3
  const a3 = bumpCell(a2, c2); // {c1: 2, c2: 1}
  const b1 = bumpCell(bumpCell(e, c2), { x: 1n, y: 2n }); // {c2: 1, c1: 1}
  const b2 = bumpCell(rt.mapOf([[{ y: 2n, x: 1n }, 1n]]), c1); // {c1: 2}
  const b3 = rt.mapOf([[c2, 1n], [c1, 2n]]); // {c1: 2, c2: 1}
  return [e, a1, a2, a3, b1, b2, b3, rt.mapOf([[c1, 1n]])];
}

test("deepStrictEqual and deepEqual agree with Lean's map equality", () => {
  const pools: rt.HashMap<unknown, unknown>[][] = [
    [tally([]), tally(["a"]), tally(["b", "b"]), tally(["a", "b", "a"]), tally(["b", "a", "a"]), tally(["a", "a"])],
    [ofPairs([]), ofPairs([[1n, 10n]]), ofPairs([[1n, 10n], [1n, 11n]]), ofPairs([[1n, 11n]]), ofPairs([[2n, 11n]])],
    cellMaps(),
  ];
  let equal = 0, different = 0;
  for (const pool of pools) {
    for (const a of pool) {
      for (const b of pool) {
        const lean = rt.mapEquals(a, b);
        if (lean) equal++;
        else different++;
        assert.equal(isDeepStrictEqual(a, b), lean, `${rt.valueEquals(a, b)}`);
        assert.equal(looseEqual(a, b), lean);
        // nested in a structure and an array
        assert.equal(isDeepStrictEqual({ m: a, l: [a] }, { m: b, l: [b] }), lean);
      }
    }
  }
  // both answers occur, among them for different maps
  assert.ok(equal > 20 && different > 20);
  // reading an old version for the comparison does not change the newer one
  assert.deepStrictEqual(cellMaps().slice(1, 4).map((m) => m.size), [1, 1, 2]);
});

test("assert.deepStrictEqual fails on maps with different entries", () => {
  assert.throws(() => assert.deepStrictEqual(tally(["a"]), tally(["b", "b"])), assert.AssertionError);
  assert.notDeepStrictEqual(tally(["a"]), tally(["b", "b"]));
  assert.deepStrictEqual(tally(["a", "b"]), tally(["b", "a"]));
});

test("structuredClone throws instead of losing the entries", () => {
  assert.throws(() => structuredClone(tally(["a"])), (e: unknown) => e instanceof Error && e.name === "DataCloneError");
  assert.throws(() => structuredClone({ m: tally(["a"]) }), (e: unknown) => e instanceof Error && e.name === "DataCloneError");
  // toMap gives a Map that clones
  assert.equal(structuredClone(rt.toMap(tally(["a", "a"]))).get("a"), 2n);
});

test("JSON.stringify writes the entries as the codecs do, or throws on a bigint", () => {
  assert.equal(JSON.stringify(rt.mapOf([["k", "v"], ["j", "w"]])), '[["k","v"],["j","w"]]');
  assert.equal(JSON.stringify(rt.setOfList(["k", "j"])), '["k","j"]');
  assert.equal(JSON.stringify({ m: rt.mapOf<string, string>([]) }), '{"m":[]}');
  // a map of Nat values: JSON.stringify cannot write a bigint
  assert.throws(() => JSON.stringify(tally(["a"])), TypeError);
});
