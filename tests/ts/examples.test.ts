// Behaviour of the generated TypeScript for Examples/. Expected values follow
// Lean's semantics. They are hand-written until M2's conformance vectors,
// which come from evaluating the Lean code itself, replace them.
import { test } from "node:test";
import assert from "node:assert/strict";

import { subtotal, tierPct, type LineItem } from "./gen/Examples/Billing.ts";
import {
  area, classify, firstOr, joinPt, PosNat_pred, quad, safeHead, stdOps, sumAcc, swap,
} from "./gen/Examples/Spike.ts";

test("subtotal sums unit price times quantity", () => {
  const items: LineItem[] = [
    { sku: "a", unitCents: 250n, qty: 2n },
    { sku: "b", unitCents: 99n, qty: 3n },
  ];
  assert.equal(subtotal(items), 797n);
  assert.equal(subtotal([]), 0n);
  // no float rounding: values beyond 2^53
  assert.equal(subtotal([{ sku: "x", unitCents: 2n ** 60n, qty: 3n }]), 3n * 2n ** 60n);
});

test("tierPct matches each enum constructor", () => {
  assert.deepEqual([tierPct("basic"), tierPct("silver"), tierPct("gold")], [0n, 5n, 15n]);
});

test("Nat subtraction truncates at zero", () => {
  assert.equal(PosNat_pred({ val: 1n }), 0n);
  // stdOps: s.length + (n - 3) + xs.length, a.push n
  assert.deepEqual(stdOps("ab", 1n, [7n], [1n]), [3n, [1n, 1n]]);
});

test("String.length counts code points", () => {
  assert.deepEqual(stdOps("👍é", 3n, [], []), [2n, [3n]]);
});

test("tagged unions", () => {
  assert.equal(area({ tag: "circle", r: 2n }), 12n);
  assert.equal(area({ tag: "rect", w: 3n, h: 4n }), 12n);
  assert.equal(area({ tag: "empty" }), 0n);
});

test("polymorphic functions and structures", () => {
  assert.equal(firstOr<string>([], "d"), "d");
  assert.equal(firstOr(["x", "y"], "d"), "x");
  assert.deepEqual(swap({ fst: 1n, snd: 2n }), { fst: 2n, snd: 1n });
  assert.equal(safeHead(["only"]), "only");
});

test("self tail recursion runs as a loop", () => {
  const xs = Array.from({ length: 5000 }, (_, i) => BigInt(i));
  assert.equal(sumAcc(xs, 0n), 4999n * 5000n / 2n);
});

test("join points and user calls", () => {
  assert.equal(classify(11n, "!"), "big!");
  assert.equal(classify(10n, "!"), "small!");
  // z = x + 1 = 3; z*z + z*x + y*z + x*y*z = 9 + 6 + 15 + 30
  assert.equal(joinPt(true, 2n, 5n), 60n);
  assert.equal(quad(3n), 12n);
});
