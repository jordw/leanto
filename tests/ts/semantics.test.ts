// Semantics every runtime must preserve (Fixtures/Semantics.lean, docs/design.md
// §3.4): Nat truncating subtraction, division by zero, Euclidean Int division,
// UIntN wrapping and shifts modulo the width, String.length in code points, an
// enum switch into a join point, simultaneous assignment, closures in loops.
// Replays every case of tests/vectors/semantics.json, whose expected values
// Lean computed (tests/vectors/Semantics.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import * as S from "./gen/Fixtures/Semantics.ts";

/** A value as the vectors encode it: numbers as decimal strings, tuples flat. */
type Json = string | boolean | null | Json[];

interface Case { fn: string; args: Json[]; result: Json }

const cases: Case[] = JSON.parse(
  readFileSync(new URL("../vectors/semantics.json", import.meta.url), "utf8"));

const nat = (v: Json | undefined): bigint => BigInt(v as string);
const nats = (v: Json | undefined): bigint[] => (v as string[]).map((s) => BigInt(s));

const pairs = (v: Json | undefined): (readonly [bigint, bigint])[] =>
  (v as string[][]).map(([k, x]) => [BigInt(k!), BigInt(x!)] as const);

/** Encodes a generated value back into the vectors' JSON form. */
function enc(v: unknown): Json {
  if (typeof v === "bigint") return String(v);
  if (typeof v === "boolean" || typeof v === "string" || v === null) return v;
  if (Array.isArray(v)) return v.map(enc);
  throw new Error(`cannot encode ${String(v)}`);
}

/** Flattens a right-nested `A × B × … ` of `width` components. */
function flat(t: unknown, width: number): Json {
  const out: Json[] = [];
  let rest: unknown = t;
  for (let i = 1; i < width; i++) {
    const pair = rest as readonly [unknown, unknown];
    out.push(enc(pair[0]));
    rest = pair[1];
  }
  out.push(enc(rest));
  return out;
}

const fns: Record<string, (a: Json[]) => Json> = {
  natArith: (a) => flat(S.natArith(nat(a[0]), nat(a[1])), 5),
  natCmp: (a) => flat(S.natCmp(nat(a[0]), nat(a[1])), 4),
  natShifts: (a) => flat(S.natShifts(nat(a[0]), nat(a[1])), 2),
  natBits: (a) => flat(S.natBits(nat(a[0]), nat(a[1])), 3),
  natPow: (a) => flat(S.natPow(nat(a[0]), nat(a[1])), 2),
  intArith: (a) => flat(S.intArith(nat(a[0]), nat(a[1])), 5),
  intCmp: (a) => flat(S.intCmp(nat(a[0]), nat(a[1])), 2),
  intUnary: (a) => flat(S.intUnary(nat(a[0])), 3),
  u8Arith: (a) => flat(S.u8Arith(nat(a[0]), nat(a[1])), 5),
  u8Bits: (a) => flat(S.u8Bits(nat(a[0]), nat(a[1])), 5),
  u8Cmp: (a) => flat(S.u8Cmp(nat(a[0]), nat(a[1])), 2),
  u8Unary: (a) => flat(S.u8Unary(nat(a[0])), 2),
  u8OfNat: (a) => enc(S.u8OfNat(nat(a[0]))),
  u16Arith: (a) => flat(S.u16Arith(nat(a[0]), nat(a[1])), 5),
  u16Bits: (a) => flat(S.u16Bits(nat(a[0]), nat(a[1])), 5),
  u16Cmp: (a) => flat(S.u16Cmp(nat(a[0]), nat(a[1])), 2),
  u16Unary: (a) => flat(S.u16Unary(nat(a[0])), 2),
  u16OfNat: (a) => enc(S.u16OfNat(nat(a[0]))),
  u32Arith: (a) => flat(S.u32Arith(nat(a[0]), nat(a[1])), 5),
  u32Bits: (a) => flat(S.u32Bits(nat(a[0]), nat(a[1])), 5),
  u32Cmp: (a) => flat(S.u32Cmp(nat(a[0]), nat(a[1])), 2),
  u32Unary: (a) => flat(S.u32Unary(nat(a[0])), 2),
  u32OfNat: (a) => enc(S.u32OfNat(nat(a[0]))),
  u64Arith: (a) => flat(S.u64Arith(nat(a[0]), nat(a[1])), 5),
  u64Bits: (a) => flat(S.u64Bits(nat(a[0]), nat(a[1])), 5),
  u64Cmp: (a) => flat(S.u64Cmp(nat(a[0]), nat(a[1])), 2),
  u64Unary: (a) => flat(S.u64Unary(nat(a[0])), 2),
  u64OfNat: (a) => enc(S.u64OfNat(nat(a[0]))),
  u64PairsEq: (a) => enc(S.u64PairsEq(nats(a[0]), nats(a[1]))),
  strLen: (a) => enc(S.strLen(a[0] as string)),
  pick: (a) => enc(S.pick(a[0] as S.Color, nat(a[1]))),
  swapLoop: (a) => flat(S.swapLoop(nat(a[0]), nat(a[1]), nat(a[2])), 2),
  captureLoop: (a) => enc(S.captureLoop(nats(a[0]))),
  closures: (a) => enc(S.closures(nats(a[0]))),
  selfRefs: (a) => enc(S.selfRefs(nats(a[0]))),
  adders: (a) => enc(S.adders(nats(a[0]), nat(a[1]))),
  pickers: (a) => enc(S.pickers(nats(a[0]), nat(a[1]))),
  // a `Char` is a string of one code point
  strChars: (a) => enc(S.strChars(a[0] as string)),
  strOfChars: (a) => enc(S.strOfChars(a[0] as string[])),
  strUpper: (a) => enc(S.strUpper(a[0] as string)),
  strPush: (a) => flat(S.strPush(a[0] as string, a[1] as string), 2),
  strSplitOn: (a) => enc(S.strSplitOn(a[0] as string, a[1] as string)),
  charsOps: (a) => flat(S.charsOps(a[0] as string, a[1] as string), 3),
  charCode: (a) => enc(S.charCode(a[0] as string)),
  charOfNat: (a) => enc(S.charOfNat(nat(a[0]))),
  charCmp: (a) => flat(S.charCmp(a[0] as string, a[1] as string), 3),
  charVsLits: (a) => flat(S.charVsLits(a[0] as string), 3),
  charClass: (a) => flat(S.charClass(a[0] as string), 6),
  charCase: (a) => flat(S.charCase(a[0] as string), 3),
  // panics return the type's default
  bangs: (a) => flat(S.bangs(nats(a[0]), nat(a[1])), 3),
  arrBang: (a) => enc(S.arrBang(a[0] as string[], nat(a[1]))),
  optBang: (a) => enc(S.optBang(a[0] === null ? null : nat(a[0]))),
  panicStr: (a) => enc(S.panicStr(nat(a[0]))),
  panicTail: (a) => enc(S.panicTail(nats(a[0]))),
  panicChar: (a) => enc(S.panicChar(a[0] as string)),
  setOps: (a) => flat(S.setOps(nats(a[0]), nats(a[1])), 3),
  distinctChars: (a) => flat(S.distinctChars(a[0] as string), 2),
  foldrOps: (a) => flat(S.foldrOps(nats(a[0])), 2),
  idxOps: (a) => flat(S.idxOps(nats(a[0])), 4),
  setAlgebra: (a) => flat(S.setAlgebra(nats(a[0]), nats(a[1])), 6),
  mapAlgebra: (a) => flat(S.mapAlgebra(pairs(a[0]), pairs(a[1])), 3),
  orderFree: (a) => flat(S.orderFree(nats(a[0]),
    (a[1] as string[][]).map(([k, x]) => [k!, BigInt(x!)] as const)), 7),
  valueKeys: (a) => flat(S.valueKeys(pairs(a[0]),
    (a[1] as string[][]).map(([k, x]) => [k!, BigInt(x!)] as const)), 6),
};

test("every vector of tests/vectors/semantics.json matches Lean", () => {
  const failures: string[] = [];
  for (const c of cases) {
    const f = fns[c.fn];
    if (f === undefined) {
      failures.push(`unknown fn ${c.fn}`);
      continue;
    }
    let actual: Json;
    try {
      actual = f(c.args);
    } catch (e) {
      actual = `threw ${String(e)}`;
    }
    if (JSON.stringify(actual) !== JSON.stringify(c.result)) {
      failures.push(`${c.fn}(${JSON.stringify(c.args)}): expected ${JSON.stringify(c.result)}, got ${JSON.stringify(actual)}`);
    }
  }
  assert.deepEqual(failures, []);
  assert.ok(cases.length > 7000, `only ${cases.length} cases`);
});
