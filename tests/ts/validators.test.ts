// Luhn and IBAN validation (Examples/Validators.lean): every verdict and
// check digit as in Lean (tests/vectors/validators.json, from
// tests/vectors/Validators.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { ibanCheckDigits, ibanValid, luhnCheckDigit, luhnValid } from "./gen/Examples/Validators.ts";

interface V {
  luhn: { input: string; valid: boolean; checkDigit: string }[];
  iban: { input: string; valid: boolean }[];
  ibanCheckDigits: { country: string; bban: string; checkDigits: string; valid: boolean }[];
}
const v: V = JSON.parse(readFileSync(new URL("../vectors/validators.json", import.meta.url), "utf8"));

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
