// Values a host builds itself, rather than decodes with a codec, passed to
// generated code (Fixtures/HostBoundary.lean; Lean's results in
// tests/vectors/HostBoundary.lean). TS audit #3: a map key with properties its
// type does not have (structural typing admits a wider object without a
// cast) is the same key, as Lean's `==` says. TS audit #15: an argument no
// Lean value is like throws a named TypeError/RangeError on entry, and a
// `match` on an unknown tag throws instead of falling through.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as rt from "./gen/runtime.ts";
import * as H from "./gen/Fixtures/HostBoundary.ts";

const lean = JSON.parse(readFileSync(new URL("../vectors/hostboundary.json", import.meta.url), "utf8")) as Record<string, string>;

/** Lean's `toString` of the results compared here. */
function show(v: unknown): string {
  if (v === null) return "none";
  if (Array.isArray(v)) return `(${v.map(show).join(", ")})`;
  return String(v);
}
const some = (v: unknown): string => (v === null ? "none" : `(some ${show(v)})`);

const k: H.Pt = { x: 1n, y: 2n };
const wide = { x: 1n, y: 2n, label: "from a wider host type" };

test("a key with an extra property is the same key (TS audit #3)", () => {
  assert.equal(some(H.lookup(rt.mapOf([[k, 5n]]), wide)), lean["lookup"]);
  const other = { x: 2n, y: 1n, label: "" };
  assert.equal(some(H.lookup(rt.mapOf([[k, 5n]]), other)), lean["lookupMissing"]);
  // the host's map holds the wide key: indexed again by Pt's fields
  assert.equal(some(H.lookup(rt.mapOf<H.Pt, bigint>([[wide, 5n]]), k)), lean["lookup"]);
  const m = H.bump(H.bump(rt.mapEmpty(), wide), k);
  assert.equal(show([H.size(m), some(H.lookup(m, k))]), lean["bumpBump"]);
  assert.equal(show(H.has(rt.mapOf([[k, 5n]]), wide)), lean["has"]);
  assert.equal(show(H.size(H.drop(rt.mapOf([[k, 5n]]), wide))), lean["dropSize"]);
  assert.equal(show(H.ptEq(k, wide)), lean["ptEq"]);
  assert.equal(show(H.tally([k, wide, { x: 2n, y: 1n }, { ...k, z: 0 } as H.Pt], k)), lean["tally"]);
  // `{ ...p, x }` in generated code keeps the host's extra property
  assert.equal(show(H.tallyShifted([k, wide, { x: 0n, y: 2n, note: "" } as H.Pt])), lean["tallyShifted"]);
});

test("keys with structures, enums and pairs inside (TS audit #3)", () => {
  const t: H.Tagged = { pt: k, color: "green", name: "a" };
  const tWide = { pt: wide, color: "green", name: "a", extra: [1, 2] } as H.Tagged;
  const m = H.bumpTagged(H.bumpTagged(rt.mapEmpty(), tWide), t);
  assert.equal(show([H.sizeTagged(m), some(H.lookupTagged(m, t))]), lean["bumpTagged"]);
  const p = H.bumpPair(H.bumpPair(rt.mapEmpty(), [wide, 1n]), [k, 1n]);
  assert.equal(show(H.sizePair(p)), lean["bumpPair"]);
});

test("a host map with two keys Lean calls equal is refused, not guessed at", () => {
  const m = rt.mapOf<H.Pt, bigint>([[k, 1n], [wide, 2n]]);
  assert.throws(() => H.lookup(m, k), { name: "TypeError", message: /two keys that Lean's == calls equal/ });
});

test("scalar arguments are checked on entry (TS audit #15)", () => {
  assert.equal(show(H.dec(5n)), lean["dec"]);
  assert.throws(() => H.dec(5 as unknown as bigint), { name: "TypeError", message: /leanto: a: expected a Nat \(a bigint\), got 5 \(a number\)/ });
  assert.throws(() => H.dec(-1n), { name: "RangeError", message: /leanto: a: expected a natural number, got -1/ });
  assert.throws(() => H.isZero(0 as unknown as bigint), TypeError);
  assert.throws(() => H.negate(1 as unknown as bigint), TypeError);
  assert.equal(show(H.u8inc(255n)), lean["u8inc"]);
  assert.throws(() => H.u8inc(300n), { name: "RangeError", message: /300 is out of range for UInt8/ });
  assert.throws(() => H.flip("true" as unknown as boolean), TypeError);
  assert.equal(show(H.len("héllo 😀")), lean["len"]);
  assert.throws(() => H.len("😀".slice(0, 1)), { name: "RangeError", message: /lone surrogate/ });
  assert.equal(show(H.orZero(4n)), lean["orZero"]);
  assert.throws(() => H.orZero(undefined as unknown as bigint | null), TypeError);
  assert.throws(() => H.pairSum([3n, 300n]), { name: "RangeError", message: /p\[1\]: 300 is out of range/ });
  assert.equal(show(H.pairSum([3n, 250n])), lean["pairSum"]);
});

test("unions and enums: an unknown tag is a named error (TS audit #15)", () => {
  assert.equal(show(H.area({ tag: "circle", r: 2n })), lean["area"]);
  assert.throws(() => H.area({ tag: "triangle", r: 2n } as unknown as H.Shape), { name: "TypeError", message: /not a Fixtures\.HostBoundary\.Shape: "triangle"/ });
  assert.throws(() => H.area({ tag: "circle" } as unknown as H.Shape), { name: "TypeError", message: /s\.r: expected a Nat/ });
  assert.equal(show(H.colorCode("blue")), lean["colorCode"]);
  assert.throws(() => H.colorCode("purple" as H.Color), { name: "TypeError", message: /not a Fixtures\.HostBoundary\.Color/ });
  // a list's elements are not checked by default, but the `match` on one is
  assert.equal(show(H.totalArea([{ tag: "circle", r: 1n }, { tag: "square", s: 3n }])), lean["totalArea"]);
  assert.throws(() => H.totalArea([{ tag: "triangle" } as unknown as H.Shape]), { name: "TypeError", message: /not a Fixtures\.HostBoundary\.Shape/ });
});

const order = (o: Partial<H.Order> = {}): H.Order => ({
  items: [{ sku: "a", qty: 2n, code: 7n }, { sku: "b", qty: 3n, code: 255n }],
  note: "n",
  discount: 1n,
  first: { sku: "c", qty: 4n, code: 0n },
  ...o,
});

test("fields of structures, options and pairs are checked by default", () => {
  assert.equal(show(H.units(order())), lean["units"]);
  assert.throws(() => H.units(order({ first: { sku: "c", qty: -4n, code: 0n } })), { name: "RangeError", message: /o\.first\.qty/ });
  assert.throws(() => H.codes(order({ first: { sku: "c", qty: 4n, code: 256n } })), { name: "RangeError", message: /o\.first\.code: 256 is out of range for UInt8/ });
  assert.throws(() => H.units(order({ discount: 1 as unknown as bigint })), { name: "TypeError", message: /o\.discount/ });
  assert.throws(() => H.units(order({ items: undefined as unknown as H.Item[] })), { name: "TypeError", message: /o\.items: expected an array/ });
});

test("setArgChecks('deep') checks every element too", () => {
  const bad = order({ items: [{ sku: "a", qty: 2n, code: 7n }, { sku: "b", qty: -3n, code: 0n }] });
  // by default (O(1) per argument) a list's elements are taken as given
  assert.doesNotThrow(() => H.units(bad));
  rt.setArgChecks("deep");
  try {
    assert.throws(() => H.units(bad), { name: "RangeError", message: /o\.items\[1\]\.qty/ });
    assert.throws(() => H.total([1n, 2 as unknown as bigint]), { name: "TypeError", message: /xs\[1\]/ });
    assert.equal(show(H.total([1n, 2n])), lean["total"]);
  } finally {
    rt.setArgChecks("shallow");
  }
});
