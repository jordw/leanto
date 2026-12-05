// The runtime's helpers for app code at the boundary with generated code:
// `nat`/`int` (number | bigint | string → bigint) and `toNumber`.
import { test } from "node:test";
import assert from "node:assert/strict";

import { int, nat, str, toNumber, uint } from "./gen/runtime.ts";

test("nat accepts non-negative safe integers, bigints and digit strings", () => {
  assert.equal(nat(0), 0n);
  assert.equal(nat(42), 42n);
  assert.equal(nat(Number.MAX_SAFE_INTEGER), 9007199254740991n);
  assert.equal(nat(10n ** 30n), 10n ** 30n);
  assert.equal(nat("123456789012345678901234567890"), 123456789012345678901234567890n);
});

test("nat rejects negative, fractional, unsafe and malformed input", () => {
  for (const bad of [-1, -1n, "-1", 1.5, NaN, Infinity, 2 ** 53, "", "1e3", "0x10", " 1", "1.0"]) {
    assert.throws(() => nat(bad as number | bigint | string), RangeError, String(bad));
  }
});

test("int accepts negatives", () => {
  assert.equal(int(-5), -5n);
  assert.equal(int("-12"), -12n);
  assert.equal(int(-(10n ** 20n)), -(10n ** 20n));
  assert.throws(() => int(0.5), RangeError);
  assert.throws(() => int("--1"), RangeError);
});

test("toNumber throws outside the safe integer range", () => {
  assert.equal(toNumber(0n), 0);
  assert.equal(toNumber(9007199254740991n), Number.MAX_SAFE_INTEGER);
  assert.equal(toNumber(-9007199254740991n), -Number.MAX_SAFE_INTEGER);
  assert.throws(() => toNumber(9007199254740992n), RangeError);
  assert.throws(() => toNumber(-9007199254740992n), RangeError);
});

test("uint checks the range of UInt8…UInt64 (TS audit #15)", () => {
  assert.equal(uint(8, 255), 255n);
  assert.equal(uint(64, "18446744073709551615"), 18446744073709551615n);
  for (const [bits, bad] of [[8, 256], [8, -1], [16, 65536n], [32, 2n ** 32n], [64, "18446744073709551616"]] as const) {
    assert.throws(() => uint(bits, bad), RangeError, `${bits} ${String(bad)}`);
  }
});

test("str rejects a lone surrogate, which no Lean string holds (TS audit #15)", () => {
  assert.equal(str("héllo 😀"), "héllo 😀");
  assert.throws(() => str("😀".slice(0, 1)), RangeError);
  assert.throws(() => str("a\udc00b"), RangeError);
});
