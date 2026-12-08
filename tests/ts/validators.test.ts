// Luhn and IBAN validation (Examples/Validators.lean): every verdict and
// check digit as in Lean (tests/vectors/validators.json, from
// tests/vectors/Validators.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { ibanCheckDigits, ibanValid, luhnCheckDigit, luhnValid, floatToI32, fitsI8, fitsI16, fitsI32, parseInt64, parseI8, parseI16, parseI32, wireCount, byteChecksum, frameValid, accI64, digitI64 } from "./gen/Examples/Validators.ts";
import * as rt from "./gen/runtime.ts";

interface V {
  luhn: { input: string; valid: boolean; checkDigit: string }[];
  iban: { input: string; valid: boolean }[];
  ibanCheckDigits: { country: string; bban: string; checkDigits: string; valid: boolean }[];
  fits: { v: string; fitsI8: boolean; fitsI16: boolean; fitsI32: boolean }[];
  parses: { input: string; i8: string | null; i16: string | null; i32: string | null; i64: string | null }[];
  floatToI32: { x: string; bits: string; i32: string }[];
  bytes: { payload: string; wireCount: string; checksum: string }[];
  frames: { count: string; payload: string; checksum: string; valid: boolean }[];
}
const v: V = JSON.parse(readFileSync(new URL("../vectors/validators.json", import.meta.url), "utf8"));
const str = (x: bigint | null): string | null => (x === null ? null : String(x));
const fbits = (bits: string): number => rt.floatFromBits(BigInt(bits));

test(`Luhn reproduces ${v.luhn.length} Lean verdicts and check digits`, () => {
  assert.equal(v.luhn.length, 110);
  for (const c of v.luhn) {
    assert.deepEqual({ valid: luhnValid(c.input), checkDigit: luhnCheckDigit(c.input) },
      { valid: c.valid, checkDigit: c.checkDigit }, c.input);
  }
});

test(`IBAN reproduces ${v.iban.length} Lean verdicts and ${v.ibanCheckDigits.length} check digits`, () => {
  assert.equal(v.iban.length, 81);
  for (const c of v.iban) assert.equal(ibanValid(c.input), c.valid, c.input);
  assert.equal(v.ibanCheckDigits.length, 50);
  for (const c of v.ibanCheckDigits) {
    const d = ibanCheckDigits(c.country, c.bban);
    assert.deepEqual({ checkDigits: d, valid: ibanValid(c.country + d + c.bban) },
      { checkDigits: c.checkDigits, valid: c.valid }, `${c.country} ${c.bban}`);
  }
});

// Fixed-width integer fields (§3.4 IntN): fits-checks (narrow-then-widen
// round trips), signed decimal parses that reject on overflow, a Float-to-
// Int32 wire count, and the 8-bit frame's length/checksum bytes
// (Examples/Validators.lean).
test(`fixed-width fields reproduce ${v.fits.length + v.parses.length + v.floatToI32.length + v.bytes.length + v.frames.length} Lean values`, () => {
  assert.equal(v.fits.length, 18);
  for (const c of v.fits)
    assert.deepEqual({ fitsI8: fitsI8(BigInt(c.v)), fitsI16: fitsI16(BigInt(c.v)), fitsI32: fitsI32(BigInt(c.v)) },
      { fitsI8: c.fitsI8, fitsI16: c.fitsI16, fitsI32: c.fitsI32 }, c.v);
  assert.equal(v.parses.length, 25);
  for (const c of v.parses)
    assert.deepEqual({ i8: str(parseI8(c.input)), i16: str(parseI16(c.input)), i32: str(parseI32(c.input)), i64: str(parseInt64(c.input)) },
      { i8: c.i8, i16: c.i16, i32: c.i32, i64: c.i64 }, c.input);
  assert.equal(v.floatToI32.length, 11);
  for (const c of v.floatToI32) assert.equal(String(floatToI32(fbits(c.bits))), c.i32, c.x);
  assert.equal(v.bytes.length, 6);
  for (const c of v.bytes)
    assert.deepEqual({ wireCount: String(wireCount(c.payload)), checksum: String(byteChecksum(c.payload)) },
      { wireCount: c.wireCount, checksum: c.checksum }, c.payload);
  assert.equal(v.frames.length, 6);
  for (const c of v.frames)
    assert.equal(frameValid(BigInt(c.count), BigInt(c.checksum), c.payload), c.valid, JSON.stringify(c));
});
