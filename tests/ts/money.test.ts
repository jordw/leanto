// Money formatting and parsing (Examples/Money.lean): every amount formats
// and parses as in Lean (tests/vectors/money.json, from tests/vectors/Money.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { convertCents, centsAdd, chargeRemainder, format, ledgerBalance, parse, percentOf, roundCents, splitCharge } from "./gen/Examples/Money.ts";
import * as rt from "./gen/runtime.ts";

interface Fmt { cents: string; format: string; parse: string | null; plain: string; parsePlain: string | null }
interface Prs { input: string; parse: string | null }
interface Round { x: string; bits: string; round: string }
interface Conv { amount: string; rate: string; rateBits: string; convert: string }
interface Pct { amount: string; pct: string; pctBits: string; percent: string }
interface Split { amount: string; n: string; split: string; remainder: string }
interface Add { a: string; b: string; sum: string }
interface Ledger { charges: string[]; balance: string }
const v: {
  format: Fmt[]; parse: Prs[]; round: Round[]; convert: Conv[]; percent: Pct[];
  split: Split[]; add: Add[]; ledger: Ledger[];
} = JSON.parse(readFileSync(new URL("../vectors/money.json", import.meta.url), "utf8"));
const str = (x: bigint | null): string | null => (x === null ? null : String(x));
// reconstruct the exact double from its IEEE-754 bits (Float.toString is C
// `%f` and does not round-trip 5e-324/1e300).
const fbits = (bits: string): number => rt.floatFromBits(BigInt(bits));

test(`format and parse reproduce ${v.format.length} Lean amounts exactly`, () => {
  assert.equal(v.format.length, 346);
  for (const c of v.format) {
    const s = format(BigInt(c.cents));
    assert.deepEqual({ format: s, parse: str(parse(s)), parsePlain: str(parse(c.plain)) },
      { format: c.format, parse: c.parse, parsePlain: c.parsePlain }, c.cents);
  }
});

test(`parse accepts and rejects ${v.parse.length} strings as Lean does`, () => {
  assert.equal(v.parse.length, 63);
  for (const c of v.parse) assert.equal(str(parse(c.input)), c.parse, JSON.stringify(c.input));
});

// Float and Int64 (§3.4): round to a cent, convert at a Float rate, apply a
// percentage, truncating splits, and the wrapping ledger (Examples/Money.lean).
test(`Float/Int64 money ops reproduce ${v.round.length + v.convert.length + v.percent.length + v.split.length + v.add.length + v.ledger.length} Lean values`, () => {
  assert.equal(v.round.length, 17);
  for (const c of v.round) assert.equal(String(roundCents(fbits(c.bits))), c.round, c.x);
  assert.equal(v.convert.length, 12);
  for (const c of v.convert)
    assert.equal(String(convertCents(BigInt(c.amount), fbits(c.rateBits))), c.convert, `${c.amount}@${c.rate}`);
  assert.equal(v.percent.length, 10);
  for (const c of v.percent)
    assert.equal(String(percentOf(BigInt(c.amount), fbits(c.pctBits))), c.percent, c.pct);
  assert.equal(v.split.length, 10);
  for (const c of v.split) {
    assert.equal(String(splitCharge(BigInt(c.amount), BigInt(c.n))), c.split);
    assert.equal(String(chargeRemainder(BigInt(c.amount), BigInt(c.n))), c.remainder);
  }
  assert.equal(v.add.length, 6);
  for (const c of v.add) assert.equal(String(centsAdd(BigInt(c.a), BigInt(c.b))), c.sum, c.a);
  assert.equal(v.ledger.length, 4);
  for (const c of v.ledger)
    assert.equal(String(ledgerBalance(c.charges.map((x) => BigInt(x)))), c.balance, JSON.stringify(c.charges));
});
