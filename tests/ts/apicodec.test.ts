// The API JSON codecs (docs/proposals/api-json.md, `--json api`) against Lean's
// own vectors: every case of tests/vectors/apicodecs.json (from
// tests/vectors/ApiCodecs.lean, written by `Leanto.EncodeApiJson` and
// `Leanto.DecodeApiJson`) is replayed here.
//   encode: the value the kind and args name encodes to the JSON text exactly, and
//     that text decodes back to the value;
//   decode: the JSON text is accepted, and the decoded value encodes to the Lean text;
//   reject: the JSON text is rejected with Lean's error, word for word.
// The text is read with rt.parseApiJson: it keeps each number's literal, so
// 4.0, 4e0 and 40e-1 are integers and 4.5, 1e-400 and 4.0000…01 are not.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import * as rt from "./apigen/runtime.ts";
import {
  BytesApiCodec, CountsApiCodec, DictApiCodec, EventApiCodec, LabelsApiCodec, MixedApiCodec, StockApiCodec,
} from "./apigen/Fixtures/ApiJson.codec.ts";

interface Vector { op: string; kind?: string; args?: string[]; type?: string; json: string; value?: string; error?: string }
const vectors: Vector[] = JSON.parse(
  readFileSync(new URL("../vectors/apicodecs.json", import.meta.url), "utf8"));

const codecs: Record<string, rt.Codec<unknown>> = {
  bytes: BytesApiCodec as rt.Codec<unknown>,
  counts: CountsApiCodec as rt.Codec<unknown>,
  dict: DictApiCodec as rt.Codec<unknown>,
  labels: LabelsApiCodec as rt.Codec<unknown>,
  event: EventApiCodec as rt.Codec<unknown>,
  mixed: MixedApiCodec as rt.Codec<unknown>,
  stock: StockApiCodec as rt.Codec<unknown>,
};

// The values of tests/vectors/ApiCodecs.lean's sampleStock, sampleMixed and encCase kinds.
const stock0 = {
  sku: "a-1", qty: 7n, total: 250, wide: 4294967295n, big: 2n ** 70n,
  tags: rt.mapOf<string, bigint>([["zeta", 1n], ["alpha", 2n], ["Éclair", 3n]]),
  byId: rt.mapOf<bigint, bigint>([[10n, 65535n], [2n, 0n]]),
  levels: rt.treeMapOf<string, bigint>([["b", 255n], ["a", 0n]]),
  note: "x\"y\n", lvl: "high",
};
const stock1 = {
  sku: "", qty: 0n, total: 0, wide: 0n, big: 0n, tags: rt.mapOf<string, bigint>([]),
  byId: rt.mapOf<bigint, bigint>([]), levels: rt.treeMapOf<string, bigint>([]), note: null, lvl: "low",
};
const mixed0 = {
  pair: [255n, 9007199254740991], res: { ok: 65535n }, opt: 3n, units: { some: undefined },
  list: [0n, 4294967295n],
};
const mixed1 = { pair: [0n, 0], res: { error: "bad" }, opt: null, units: null, list: [] };

const builders: Record<string, (args: string[]) => unknown> = {
  stock: ([i]) => (i === "0" ? stock0 : stock1),
  event: ([k]) => (k === "added" ? { tag: "added", item: stock0 } :
    k === "bumped" ? { tag: "bumped", amount: 255n } : { tag: "gone" }),
  mixed: ([i]) => (i === "0" ? mixed0 : mixed1),
  bytes: ([k]) => (k === "max" ? { a: 255n, b: 65535n, c: 4294967295n } : { a: 0n, b: 0n, c: 0n }),
  counts: ([k]) => (k === "max" ? { n: 9007199254740991, i: -9007199254740991 } : { n: 0, i: 0 }),
  dict: ([a]) => ({ m: rt.mapOf<string, bigint>(a === "keys" ?
    [["9", 1n], ["10", 2n], ["b", 3n], ["007", 4n], ["-1", 5n], ["2147483648", 6n]] :
    [["b", 1n], ["a", 255n], ["é", 7n]]) }),
};

/** The JSON text of an encoding, named by `label` when it is not JSON (a bigint leaked). */
function text(encode: () => rt.Json, label: string): string {
  const v = encode();
  try {
    return JSON.stringify(v);
  } catch (e) {
    assert.fail(`${label}: not JSON: ${(e as Error).message}`);
  }
}

function codecOf(name: string | undefined): rt.Codec<unknown> {
  const c = codecs[name ?? ""];
  assert.ok(c, `no API codec for ${name}`);
  return c;
}

test(`API codecs agree with Lean on ${vectors.length} cases`, () => {
  const kinds = new Set<string>();
  for (const v of vectors) {
    if (v.op === "encode") {
      const label = `encode ${v.kind} ${(v.args ?? []).join(" ")}`;
      const build = builders[v.kind ?? ""];
      assert.ok(build, `no TS builder for ${v.kind}`);
      kinds.add(v.kind ?? "");
      const codec = codecOf(v.kind);
      const value = build(v.args ?? []);
      assert.equal(text(() => codec.encode(value), label), v.json, `${label}: encode differs`);
      assert.equal(text(() => codec.encode(codec.decode(rt.parseApiJson(v.json))), label), v.json,
        `${label}: decode(Lean's JSON) does not encode back to it`);
    } else if (v.op === "decode") {
      const codec = codecOf(v.type);
      const decoded = codec.decode(rt.parseApiJson(v.json));
      assert.equal(text(() => codec.encode(decoded), `decode ${v.type} ${v.json}`), v.value, `decode ${v.type} ${v.json}`);
    } else if (v.op === "reject") {
      const codec = codecOf(v.type);
      assert.throws(() => codec.decode(rt.parseApiJson(v.json)), (e: unknown) =>
        e instanceof rt.DecodeError && e.message === v.error,
        `reject ${v.type} ${v.json}: expected ${JSON.stringify(v.error)}`);
    } else {
      assert.fail(`unknown op ${v.op}`);
    }
  }
  assert.deepEqual([...kinds].sort(), Object.keys(builders).sort(), "a TS builder has no Lean vector");
});

test("API codecs read a raw lone surrogate in a map key as U+FFFD, as Lean does", () => {
  const raw = `{"m":{"${String.fromCharCode(0xd800)}":1}}`;
  const decoded = DictApiCodec.decode(rt.parseApiJson(raw));
  assert.equal(text(() => DictApiCodec.encode(decoded), "raw surrogate"), '{"m":{"�":1}}');
});
