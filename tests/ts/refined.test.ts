// Decoders of refined types (Fixtures.Refined, audit finding H5): every
// case of tests/vectors/refined.json (Lean's verdicts, tests/vectors/Refined.lean)
// is decoded; a value Lean has must decode, encode back to the same text and
// give Lean's result; JSON no Lean value encodes to must throw `DecodeError`
// with the message Lean gives.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import * as rt from "./gen/runtime.ts";
import { atCursor, Cursor_at, posFact, Range_width, Shape_area } from "./gen/Fixtures/Refined.ts";
import {
  BoxesCodec, CursorCodec, EvensCodec, GridCodec, PosCodec, RangeCodec, ShapeCodec, TableCodec,
} from "./gen/Fixtures/Refined.codec.ts";

interface Case { type: string; json: string; ok?: true; result?: unknown; error?: string }
const cases: Case[] = JSON.parse(
  readFileSync(new URL("../vectors/refined.json", import.meta.url), "utf8"));

/** Per type: its codec, and the function whose result Lean gives (as JSON). */
const types: Record<string, [rt.Codec<unknown>, ((v: unknown) => unknown) | null]> = {
  Table: [TableCodec as rt.Codec<unknown>, (v) => String(atCursor(v as Parameters<typeof atCursor>[0]))],
  Grid: [GridCodec as rt.Codec<unknown>, null],
  Pos: [PosCodec as rt.Codec<unknown>, (v) => posFact(v as Parameters<typeof posFact>[0])],
  Range: [RangeCodec as rt.Codec<unknown>, (v) => String(Range_width(v as Parameters<typeof Range_width>[0]))],
  Cursor: [CursorCodec as rt.Codec<unknown>, (v) => String(Cursor_at([10n, 20n, 30n, 40n], v as Parameters<typeof Cursor_at>[1]))],
  Evens: [EvensCodec as rt.Codec<unknown>, null],
  Shape: [ShapeCodec as rt.Codec<unknown>, (v) => String(Shape_area(v as Parameters<typeof Shape_area>[0]))],
  Boxes: [BoxesCodec as rt.Codec<unknown>, null],
};

test(`decoders accept and reject ${cases.length} refined values as Lean does`, () => {
  for (const c of cases) {
    const [codec, f] = types[c.type]!;
    if (c.error !== undefined) {
      assert.throws(() => codec.decode(JSON.parse(c.json)), (e: unknown) => {
        assert.ok(e instanceof rt.DecodeError);
        assert.equal(e.message, c.error);
        return true;
      }, `${c.type} ${c.json}`);
    } else {
      const v = codec.decode(JSON.parse(c.json));
      assert.equal(JSON.stringify(codec.encode(v)), c.json);
      assert.deepEqual(f === null ? null : f(v), c.result, `${c.type} ${c.json}`);
    }
  }
});
