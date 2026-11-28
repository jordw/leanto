// Money formatting and parsing (Examples/Money.lean): every amount formats
// and parses as in Lean (tests/vectors/money.json, from tests/vectors/Money.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { format, parse } from "./gen/Examples/Money.ts";

interface Fmt { cents: string; format: string; parse: string | null; plain: string; parsePlain: string | null }
interface Prs { input: string; parse: string | null }
const v: { format: Fmt[]; parse: Prs[] } = JSON.parse(
  readFileSync(new URL("../vectors/money.json", import.meta.url), "utf8"));
const str = (x: bigint | null): string | null => (x === null ? null : String(x));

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
