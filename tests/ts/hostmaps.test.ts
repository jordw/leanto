// Maps from generated code (rt PMap) in host tests (TS audit #6). A PMap
// keeps its entries in private fields, so `assert.deepStrictEqual` calls any
// two of them equal; `rt.mapEquals`, `rt.valueEquals` and `rt.toMap` are
// what host code compares them with (docs/typescript.md). The maps compared
// are built by generated code (Fixtures/Collections.lean) or `rt.mapOf`.
import { test } from "node:test";
import assert from "node:assert/strict";
import * as rt from "./gen/runtime.ts";
import { ofPairs, tally } from "./gen/Fixtures/Collections.ts";

test("deepStrictEqual cannot tell generated maps apart (why mapEquals exists)", () => {
  // documented in docs/typescript.md; if this starts failing, the
  // documentation is out of date
  assert.deepStrictEqual(tally(["a"]), tally(["b", "b"]));
});

test("mapEquals compares entries, whatever the maps' histories", () => {
  assert.ok(rt.mapEquals(tally(["a", "b", "a"]), tally(["b", "a", "a"])));
  assert.ok(!rt.mapEquals(tally(["a"]), tally(["b"])));
  assert.ok(!rt.mapEquals(tally(["a"]), tally(["a", "a"])));
  assert.ok(!rt.mapEquals(tally(["a"]), tally(["a", "b"])));
  assert.ok(rt.mapEquals(ofPairs([[1n, 10n], [1n, 11n]]), ofPairs([[1n, 11n]])));
  // a host Map with the same entries
  assert.ok(rt.mapEquals(new Map([["a", 2n]]), tally(["a", "a"])));
});

test("keys and values that are objects compare by value", () => {
  const a = rt.mapOf([[{ x: 1n, y: 2n }, [{ tag: "some", v: 1n }]]]);
  const b = rt.mapOf([[{ y: 2n, x: 1n }, [{ v: 1n, tag: "some" }]]]);
  const c = rt.mapOf([[{ x: 1n, y: 2n }, [{ tag: "some", v: 2n }]]]);
  const d = rt.mapOf([[{ x: 9n, y: 9n }, [{ tag: "some", v: 1n }]]]);
  assert.ok(rt.mapEquals(a, b));
  assert.ok(!rt.mapEquals(a, c));
  assert.ok(!rt.mapEquals(a, d));
  // nested in structures and arrays
  assert.ok(rt.valueEquals({ m: a, l: [b] }, { m: b, l: [a] }));
  assert.ok(!rt.valueEquals({ m: a, l: [b] }, { m: b, l: [c] }));
  assert.ok(!rt.valueEquals({ m: a }, { m: a, n: 1n }));
  assert.ok(!rt.valueEquals([1n], { 0: 1n }));
  assert.ok(!rt.valueEquals(null, undefined));
});

test("toMap gives host tools a Map", () => {
  const a = tally(["a", "b", "a"]);
  assert.ok(rt.toMap(a) instanceof Map);
  assert.deepStrictEqual(rt.toMap(a), rt.toMap(tally(["b", "a", "a"])));
  assert.notDeepStrictEqual(rt.toMap(tally(["a"])), rt.toMap(tally(["b", "b"])));
  assert.equal(structuredClone(rt.toMap(a)).get("a"), a.get("a"));
  // object keys: deepStrictEqual compares them by value
  assert.notDeepStrictEqual(rt.toMap(rt.mapOf([[{ x: 1n }, 1n]])), rt.toMap(rt.mapOf([[{ x: 2n }, 1n]])));
  assert.deepStrictEqual(rt.toMap(rt.mapOf([[{ x: 1n }, 1n]])), rt.toMap(rt.mapOf([[{ x: 1n }, 1n]])));
});
