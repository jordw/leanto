// Int and fixed-width integers (Fixtures/Numbers.lean). Expected values are
// Lean's: `#eval (-7 : Int) / 2 = -4`, `(-7 : Int) % 2 = 1`, and so on.
import { test } from "node:test";
import assert from "node:assert/strict";

import {
  absDiff, clampToNat, divMod, intOps, isNeg, mix, natToU16, sign, u8ToNat, udiv, wrap64, wrap8,
} from "./gen/Fixtures/Numbers.ts";

test("Int / and % are Euclidean, and zero-safe", () => {
  assert.deepEqual(divMod(7n, 2n), [3n, 1n]);
  assert.deepEqual(divMod(-7n, 2n), [-4n, 1n]);
  assert.deepEqual(divMod(7n, -2n), [-3n, 1n]);
  assert.deepEqual(divMod(-7n, -2n), [4n, 1n]);
  assert.deepEqual(divMod(-6n, 3n), [-2n, 0n]);
  assert.deepEqual(divMod(5n, 0n), [0n, 5n]);
  assert.deepEqual(divMod(-5n, 0n), [0n, -5n]);
});

test("Int arithmetic and conversions", () => {
  assert.equal(intOps(3n, 4n), -3n + 8n - (3n - 4n));
  assert.equal(clampToNat(-3n), 0n);
  assert.equal(clampToNat(3n), 3n);
  assert.equal(absDiff(3n, 10n), 7n);
  assert.equal(isNeg(-1n), true);
  assert.equal(isNeg(0n), false);
  assert.deepEqual([sign(-5n), sign(0n), sign(9n)], [-1n, 0n, 1n]);
});

test("UIntN wraps modulo 2^N", () => {
  assert.equal(wrap64(2n ** 63n, 2n), 1n);
  assert.equal(wrap64(2n ** 64n - 1n, 1n), 0n);
  assert.equal(wrap8(3n, 5n), 254n);
  assert.equal(mix(0xFFFFFFFFn), BigInt.asUintN(32, 0xFFFFFFFFn << 5n) ^ ((0xFFFFFFFFn >> 3n) & 0xFFFFn));
  assert.equal(u8ToNat(255n), 256n);
  assert.equal(natToU16(70000n), 70000n % 65536n);
  assert.deepEqual(udiv(7n, 0n), [0n, 7n]);
});
