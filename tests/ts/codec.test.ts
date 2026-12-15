// JSON codecs (docs/design.md §3.5) against Lean's own encoding: every case
// of tests/vectors/codecs.json (from tests/vectors/Codecs.lean, written by
// `Leanto.EncodeJson`) is computed again here from its kind and args; the
// generated codec must decode Lean's JSON to that value, and encode the
// value to Lean's JSON text exactly. Then round trips over random values,
// and decoders' errors on malformed input.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import * as rt from "./gen/runtime.ts";
import { TierCodec, LineItemCodec, decodeLineItem, encodeLineItem } from "./gen/Examples/Cart.codec.ts";
import { run as orsetRun, type Op as OrOp } from "./gen/Examples/ORSet.ts";
import { ReplicaCodec, StateCodec } from "./gen/Examples/ORSet.codec.ts";
import * as paxos from "./gen/Examples/Paxos.ts";
import * as paxosC from "./gen/Examples/Paxos.codec.ts";
import * as raft from "./gen/Examples/Raft.ts";
import * as raftC from "./gen/Examples/Raft.codec.ts";
import { Version_parse } from "./gen/Examples/Semver.ts";
import { VersionCodec } from "./gen/Examples/Semver.codec.ts";
import { order } from "./gen/Fixtures/Classes.ts";
import { MoneyCodec } from "./gen/Fixtures/Classes.codec.ts";
import { split } from "./gen/Fixtures/Lib.ts";
import { OrderCodec } from "./gen/Fixtures/Lib.codec.ts";
import { bumpA, meters, mkItem, narrow, oddSample, widths } from "./gen/Fixtures/Regress.ts";
import { LabeledCodec, MeterCodec, NarrowCodec, OddCodec, PtCodec as RPtCodec, WideCodec } from "./gen/Fixtures/Regress.codec.ts";
import { ColorCodec, PtCodec as SPtCodec, SuitCodec } from "./gen/Fixtures/Semantics.codec.ts";
import { PosNat_one, swap } from "./gen/Fixtures/Spike.ts";
import { PairCodec, PosNatCodec, ShapeCodec } from "./gen/Fixtures/Spike.codec.ts";
import { type Chain, Expr_chain, type Tree, Tree_full, Tree_path, Value_sample } from "./gen/Fixtures/Trees.ts";
import { ChainCodec, ExprCodec, TreeCodec, ValueCodec, decodeChain } from "./gen/Fixtures/Trees.codec.ts";
import { mkSlots, parseNested } from "./gen/Fixtures/NestedOption.ts";
import { SlotsCodec } from "./gen/Fixtures/NestedOption.codec.ts";
import { holderOfOpts, mkHolder, parseOpts } from "./gen/Fixtures/GenericOption.ts";
import { Holder_at_OptionTCodec } from "./gen/Fixtures/GenericOption.codec.ts";
import { mkDir, mkRate, mkShapes } from "./gen/Fixtures/JsonNames.ts";
import { DirCodec as NDirCodec, RateCodec as NRateCodec, ShapeCodec as NShapeCodec } from "./gen/Fixtures/JsonNames.codec.ts";
import { OrderingCodec } from "./gen/Lean.codec.ts";

interface Vector { kind: string; args: string[]; json: string }
const vectors: Vector[] = JSON.parse(
  readFileSync(new URL("../vectors/codecs.json", import.meta.url), "utf8"));

/** A codec and a value of its type, the type forgotten. */
interface Case { codec: rt.Codec<unknown>; value: unknown }
function c<T>(codec: rt.Codec<T>, value: T): Case {
  return { codec: codec as rt.Codec<unknown>, value };
}

/** Structural equality; maps compare as sets of entries (by this equality). */
function same(a: unknown, b: unknown): boolean {
  if (a instanceof rt.TreeMap && b instanceof rt.TreeMap) return same(rt.treeMapToList(a), rt.treeMapToList(b));
  if (a instanceof Map && b instanceof Map) {
    if (a.size !== b.size) return false;
    for (const [k, v] of a) {
      if (![...b].some(([k2, v2]) => same(k, k2) && same(v, v2))) return false;
    }
    return true;
  }
  if (Array.isArray(a) && Array.isArray(b)) return a.length === b.length && a.every((x, i) => same(x, b[i]));
  if (typeof a === "object" && typeof b === "object" && a !== null && b !== null && !Array.isArray(a) && !Array.isArray(b)) {
    const ka = Object.keys(a).sort(); const kb = Object.keys(b).sort();
    return same(ka, kb) && ka.every((k) => same((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]));
  }
  return a === b;
}

const paxosCfgs: paxos.Config[] = [
  { size: 3n, dropPct: 0n, timeoutPct: 2n }, { size: 5n, dropPct: 10n, timeoutPct: 5n },
  { size: 7n, dropPct: 30n, timeoutPct: 10n }];
const raftCfgs: raft.Config[] = [
  { size: 3n, timeoutPct: 3n, heartbeatPct: 10n, clientPct: 8n, crashPct: 0n, partitionPct: 0n, dropPct: 0n, dupPct: 0n },
  { size: 5n, timeoutPct: 3n, heartbeatPct: 8n, clientPct: 5n, crashPct: 1n, partitionPct: 1n, dropPct: 10n, dupPct: 5n }];
const orsetOps: OrOp[] = [
  { tag: "add", replica: 0n, elem: "a" }, { tag: "add", replica: 1n, elem: "b" }, { tag: "add", replica: 0n, elem: "𝄞" },
  { tag: "remove", replica: 0n, elem: "a" }, { tag: "merge", dst: 1n, src: 0n }, { tag: "add", replica: 2n, elem: "é" },
  { tag: "merge", dst: 2n, src: 1n }, { tag: "remove", replica: 2n, elem: "b" }, { tag: "add", replica: 1n, elem: "a" },
  { tag: "merge", dst: 0n, src: 2n }];

const paxosStep = rt.prodCodec(paxosC.NodeCodec, rt.listCodec(paxosC.PacketCodec));
const raftStep = rt.prodCodec(raftC.NodeCodec, rt.listCodec(raftC.PacketCodec));
const wide = { a: 1n, b: 2n, c: 3n };

const kinds: Record<string, (args: string[]) => Case> = {
  "paxos.simulate": ([i, seed, steps]) =>
    c(paxosC.ClusterCodec, paxos.simulate(paxosCfgs[Number(i)]!, BigInt(seed!), BigInt(steps!))),
  "raft.simulate": ([i, seed, steps]) =>
    c(raftC.ClusterCodec, raft.simulate(raftCfgs[Number(i)]!, BigInt(seed!), BigInt(steps!))),
  "paxos.step.propose": () => c(paxosStep, paxos.step(paxos.Node_init(1n, [0n, 2n]), { tag: "propose", v: "v\"1\"" })),
  "paxos.step.timeout": () => c(paxosStep, paxos.step(paxos.Node_init(1n, [0n, 2n]), { tag: "timeout" })),
  "raft.step.timeout": () => c(raftStep, raft.step(raft.Node_init(1n, [0n, 2n]), { tag: "electionTimeout" })),
  "raft.step.request": () => c(raftStep, raft.step(raft.Node_init(1n, [0n, 2n]), { tag: "clientRequest", cmd: "set x" })),
  "orset.run": ([k]) => c(rt.listCodec(ReplicaCodec), orsetRun(3n, orsetOps.slice(0, Number(k)))),
  "semver.parse": ([s]) => c(rt.optionCodec(VersionCodec), Version_parse(s!)),
  "cart.items": () => c(rt.listCodec(LineItemCodec), [
    { sku: "a-1", unitCents: 250n, qty: 3n }, { sku: "", unitCents: 0n, qty: 18446744073709551616n }]),
  "cart.tiers": () => c(rt.listCodec(TierCodec), ["basic", "silver", "gold"]),
  "trees.full": ([w, d]) => c(TreeCodec, Tree_full(BigInt(w!), BigInt(d!), "n")),
  "trees.path": ([n]) => c(TreeCodec, Tree_path(BigInt(n!))),
  "trees.value": ([n]) => c(ValueCodec, Value_sample(BigInt(n!))),
  "trees.expr": ([n]) => c(ExprCodec, Expr_chain(BigInt(n!))),
  "spike.pair": () => c(PairCodec(rt.stringCodec), swap({ fst: "x", snd: "y" })),
  "spike.pairNat": () => c(PairCodec(rt.natCodec), swap({ fst: 1n, snd: 2n })),
  "spike.shapes": () => c(rt.listCodec(ShapeCodec), [{ tag: "circle", r: 2n }, { tag: "rect", w: 3n, h: 4n }, { tag: "empty" }]),
  "spike.posnat": () => c(PosNatCodec, PosNat_one()),
  "regress.labeled": () => c(rt.listCodec(LabeledCodec), [mkItem("t"), { tag: "blank" }]),
  "regress.odd": () => c(rt.listCodec(OddCodec), oddSample()),
  "regress.wide": () => c(rt.prodCodec(NarrowCodec, WideCodec), [narrow(bumpA(wide)), bumpA(wide)]),
  "regress.pt": () => c(rt.listCodec(RPtCodec), [{ x: 0n, y: -5n }, { x: 7n, y: 123456789012345678901234567890n }]),
  "regress.widths": () => c(rt.prodCodec(rt.uintCodec(8), rt.uintCodec(64)), widths(4294967295n)),
  "regress.meters": ([n]) => c(rt.listCodec(MeterCodec), meters(BigInt(n!))),
  "semantics.pt": () => c(SPtCodec, { x: -1n, y: 1n }),
  "semantics.enums": () => c(rt.prodCodec(SuitCodec, rt.listCodec(ColorCodec)), ["spades", ["red", "blue"]]),
  "lib.split": () => c(rt.prodCodec(rt.listCodec(OrderCodec), rt.listCodec(OrderCodec)), split([
    { id: "o1", cents: 5n, paid: true }, { id: "o\n2", cents: 0n, paid: false }])),
  "classes.money": () => c(rt.listCodec(MoneyCodec), [{ cents: 0n }, { cents: 12345n }]),
  "classes.order": () => c(rt.listCodec(OrderingCodec), [order(1n, 2n), order(2n, 2n), order(3n, 2n)]),
  "builtin.strings": () => c(rt.listCodec(rt.stringCodec),
    ["", "\"quoted\" \\ back", "tab\tnl\ncr\rff\fbs\bnul\0us\x1f del\x7f", "é 𝄞   "]),
  "builtin.chars": () => c(rt.listCodec(rt.charCodec), ["a", "\"", "\0", "é", "𝄞", "￿"]),
  "builtin.except": () => c(rt.listCodec(rt.exceptCodec(rt.stringCodec, rt.natCodec)), [{ ok: 3n }, { error: "bad" }]),
  "builtin.optionUnit": () => c(rt.listCodec(rt.boxedOptionCodec(rt.unitCodec)), [null, { some: undefined }]),
  "builtin.options": () => c(rt.listCodec(rt.optionCodec(rt.natCodec)), [null, 0n]),
  "builtin.nestedOptions": () =>
    c(rt.listCodec(rt.boxedOptionCodec(rt.optionCodec(rt.natCodec))), [null, { some: null }, { some: 0n }]),
  "builtin.optionMap": () =>
    c(rt.mapCodec(rt.stringCodec, rt.optionCodec(rt.natCodec)), rt.mapOf<string, bigint | null>([["a", null], ["b", 2n]])),
  "nested.slots": ([o, b]) => c(SlotsCodec, mkSlots(parseNested(o!), b === "t")),
  "generic.holder": ([a]) => c(Holder_at_OptionTCodec(rt.natCodec), mkHolder(parseOpts(a!))),
  "generic.holderOpts": ([a]) => c(Holder_at_OptionTCodec(rt.natCodec), holderOfOpts(parseOpts(a!))),
  "builtin.uints": () => c(rt.prodCodec(rt.uintCodec(8), rt.prodCodec(rt.uintCodec(16), rt.prodCodec(rt.uintCodec(32), rt.uintCodec(64)))),
    [255n, [65535n, [4294967295n, 18446744073709551615n]]]),
  "builtin.ints": () => c(rt.listCodec(rt.intCodec), [0n, -1n, 1n, -18446744073709551617n]),
  "builtin.bigNats": ([k]) => c(rt.listCodec(rt.natCodec), [7n ** BigInt(k!), 10n ** BigInt(k!) + 1n]),
  "builtin.bigInts": ([k]) => c(rt.listCodec(rt.intCodec), [-(7n ** BigInt(k!)), -(10n ** BigInt(k!)) - 1n]),
  "builtin.map": () => c(rt.mapCodec(rt.prodCodec(rt.stringCodec, rt.natCodec), rt.boolCodec),
    rt.mapOf<readonly [string, bigint], boolean>([[["b", 2n], true], [["a", 10n], false], [["a", 9n], true]])),
  "builtin.set": () => c(rt.setCodec(rt.stringCodec), rt.setOfList(["z", "é", "𝄞", "", "a"])),
  "builtin.treeMap": () => c(rt.treeMapCodec(rt.stringCodec, rt.natCodec),
    rt.treeMapOf<string, bigint>([["z", 1n], ["", 2n], ["é", 3n], ["😀", 4n], ["a", 5n], ["a", 6n]])),
  "builtin.treeSet": () => c(rt.treeSetCodec(rt.intCodec), rt.treeSetOf<bigint>([3n, -1n, 2n, 3n])),
  // JSON keys and tags are Lean's names, not the generated identifiers (`δ`, not `d`)
  "names.rate": ([n]) => c(NRateCodec, mkRate(BigInt(n!))),
  "names.shapes": ([n]) => c(rt.listCodec(NShapeCodec), mkShapes(BigInt(n!))),
  "names.dir": ([n]) => c(NDirCodec, mkDir(BigInt(n!))),
  "builtin.unit": () => c(rt.unitCodec, undefined),
};

test(`codecs agree with Lean's encoding on ${vectors.length} values`, () => {
  const seen = new Set<string>();
  for (const v of vectors) {
    const mk = kinds[v.kind];
    assert.ok(mk, `no TS case for ${v.kind}`);
    seen.add(v.kind);
    const { codec, value } = mk(v.args);
    const label = `${v.kind} ${v.args.join(" ")}`;
    assert.ok(same(codec.decode(JSON.parse(v.json)), value), `${label}: decode(Lean's JSON) differs`);
    assert.equal(JSON.stringify(codec.encode(value)), v.json, `${label}: encode differs`);
    assert.equal(rt.stringifyJson(codec.encode(value)), v.json, `${label}: stringifyJson differs`);
    // the same on the work stack (what encode/decode fall back to on deep values)
    assert.ok(same(rt.decodeIterative(codec, JSON.parse(v.json)), value), `${label}: decodeIterative(Lean's JSON) differs`);
    assert.equal(JSON.stringify(rt.encodeIterative(codec, value)), v.json, `${label}: encodeIterative differs`);
  }
  assert.deepEqual([...seen].sort(), Object.keys(kinds).sort(), "a TS case has no Lean vector");
});

test("decode ∘ encode is the identity on the Lean vectors' values, encode ∘ decode on their text", () => {
  for (const v of vectors) {
    const { codec, value } = kinds[v.kind]!(v.args);
    const text = JSON.stringify(codec.encode(value));
    assert.ok(same(codec.decode(JSON.parse(text)), value), v.kind);
    assert.equal(JSON.stringify(codec.encode(codec.decode(JSON.parse(v.json)))), v.json, v.kind);
  }
});

// Random values: a small seeded generator.
let seed = 12345;
function rand(n: number): number {
  seed = (seed * 1103515245 + 12345) % 2147483648;
  return seed % n;
}
const chars = ["a", "Z", "0", "\"", "\\", "\n", "\0", "é", "𝄞", " ", "", "￿"];
const str = () => Array.from({ length: rand(5) }, () => chars[rand(chars.length)]!).join("");
const big = () => [0n, 1n, 2n ** 64n - 1n, 2n ** 64n, 10n ** 30n, BigInt(rand(1000))][rand(6)]!;
const list = <T>(f: () => T): T[] => Array.from({ length: rand(4) }, f);
const ballot = (): paxos.Ballot => ({ round: big(), node: big() });
const msg = (): paxos.Msg => [
  (): paxos.Msg => ({ tag: "prepare", b: ballot() }),
  (): paxos.Msg => ({ tag: "promise", b: ballot(), accepted: rand(2) ? null : [ballot(), str()] }),
  (): paxos.Msg => ({ tag: "nack", b: ballot(), promised: ballot() }),
  (): paxos.Msg => ({ tag: "decided", v: str() }),
][rand(4)]!();

test("random values round-trip and encode deterministically", () => {
  const cases: (() => Case)[] = [
    () => c(rt.listCodec(paxosC.PacketCodec), list(() => ({ src: big(), dst: big(), msg: msg() }))),
    () => c(rt.listCodec(LineItemCodec), list(() => ({ sku: str(), unitCents: big(), qty: big() }))),
    () => c(rt.listCodec(RPtCodec), list(() => ({ x: big(), y: rand(2) ? -big() : big() }))),
    () => c(PairCodec(rt.optionCodec(rt.charCodec)), { fst: rand(2) ? null : "𝄞", snd: chars[rand(chars.length)]! }),
    () => c(SlotsCodec, {
      nested: [null, { some: null }, { some: big() }][rand(3)]!,
      unit: rand(2) ? null : { some: undefined },
      values: list(() => [null, { some: null }, { some: str() }][rand(3)]!),
    }),
    () => c(StateCodec, (() => {
      const tags = list(() => [str(), { replica: big(), counter: big() }] as const);
      return { adds: rt.setOfList(tags), removed: rt.setOfList(tags.slice(0, 1)) };
    })()),
    () => c(rt.mapCodec(rt.stringCodec, rt.listCodec(rt.intCodec)), rt.mapOf(list(() => [str(), list(() => -big())] as const))),
  ];
  for (let i = 0; i < 2000; i++) {
    const { codec, value } = cases[i % cases.length]!();
    const text = JSON.stringify(codec.encode(value));
    const back = codec.decode(JSON.parse(text));
    assert.ok(same(back, value), text);
    assert.equal(JSON.stringify(codec.encode(back)), text);
  }
});

test("maps and sets encode the same whatever their insertion order", () => {
  const a = rt.mapOf<string, bigint>([["x", 1n], ["𝄞", 2n], ["", 3n]]);
  const b = rt.mapOf<string, bigint>([["", 3n], ["x", 1n], ["𝄞", 2n]]);
  const m = rt.mapCodec(rt.stringCodec, rt.natCodec);
  assert.equal(JSON.stringify(m.encode(a)), JSON.stringify(m.encode(b)));
  assert.equal(JSON.stringify(m.encode(a)), '[["x","1"],["","3"],["𝄞","2"]]');
});

test("encodeT/decodeT for types without parameters", () => {
  const item = { sku: "a", unitCents: 1n, qty: 2n };
  assert.deepEqual(encodeLineItem(item), { sku: "a", unitCents: "1", qty: "2" });
  assert.deepEqual(decodeLineItem({ sku: "a", unitCents: "1", qty: "2", extra: 1 }), item);
});

test("decoders reject malformed input with the JSON path", () => {
  const bad: [rt.Codec<unknown>, unknown, string][] = [
    [LineItemCodec as rt.Codec<unknown>, { sku: "a", unitCents: 1, qty: "2" }, "$.unitCents: expected a Nat as a string of decimal digits, got the number 1"],
    [LineItemCodec as rt.Codec<unknown>, { sku: "a", qty: "2" }, `$: missing field "unitCents"`],
    [LineItemCodec as rt.Codec<unknown>, [], "$: expected a LineItem (an object), got an array"],
    [rt.listCodec(LineItemCodec) as rt.Codec<unknown>, [{ sku: "a", unitCents: "1", qty: "-2" }], `$[0].qty: expected a Nat as a string of decimal digits, got the string "-2"`],
    [rt.natCodec as rt.Codec<unknown>, "007", `$: expected a Nat as a string of decimal digits, got the string "007"`],
    [rt.intCodec as rt.Codec<unknown>, "-0", `$: expected an Int as a string of decimal digits, got the string "-0"`],
    [rt.uintCodec(8) as rt.Codec<unknown>, "256", "$: 256 is out of range for UInt8"],
    // more digits than the bound: rejected before parsing, and not echoed (TS audit #17)
    [rt.uintCodec(8) as rt.Codec<unknown>, "1234", "$: 123… (4 digits) is out of range for UInt8"],
    [rt.uintCodec(64) as rt.Codec<unknown>, "9".repeat(1_000_000), `$: ${"9".repeat(20)}… (1000000 digits) is out of range for UInt64`],
    [rt.uintCodec(8) as rt.Codec<unknown>, "0256", `$: expected a UInt8 as a string of decimal digits, got the string "0256"`],
    [ShapeCodec as rt.Codec<unknown>, { tag: "square" }, `$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got the string "square"`],
    [ShapeCodec as rt.Codec<unknown>, { tag: "rect", w: "1" }, `$: missing field "h"`],
    // an inherited tag is not the value's own (TS audit #17)
    [ShapeCodec as rt.Codec<unknown>, Object.create({ tag: "rect" }), `$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got nothing`],
    [TierCodec as rt.Codec<unknown>, "platinum", `$: expected a constructor of Tier ("basic", "silver", "gold"), got the string "platinum"`],
    [rt.charCodec as rt.Codec<unknown>, "ab", `$: expected a Char (a string of one code point), got the string "ab"`],
    [rt.charCodec as rt.Codec<unknown>, "\uD800", `$: expected a Char (a string of one code point), got the string "\\ud800"`],
    [rt.stringCodec as rt.Codec<unknown>, "x\uDC00", "$: a string with a lone surrogate is not a Lean String"],
    [rt.prodCodec(rt.natCodec, rt.natCodec) as rt.Codec<unknown>, ["1"], "$: expected a pair (an array of 2 elements), got an array"],
    [rt.setCodec(rt.natCodec) as rt.Codec<unknown>, ["1", "1"], "$: duplicate element in a set"],
    [rt.mapCodec(rt.natCodec, rt.boolCodec) as rt.Codec<unknown>, [["1", true], ["2"]], "$[1]: expected a [key, value] pair, got an array"],
    [rt.exceptCodec(rt.stringCodec, rt.natCodec) as rt.Codec<unknown>, { okay: "1" }, `$: expected an object {"ok": ...} or {"error": ...}, got an object`],
    [rt.boxedOptionCodec(rt.unitCodec) as rt.Codec<unknown>, {}, `$: missing field "some"`],
    [paxosC.PacketCodec as rt.Codec<unknown>, { src: "0", dst: "1", msg: { tag: "promise", b: { round: "1", node: "x" }, accepted: null } },
      `$.msg.b.node: expected a Nat as a string of decimal digits, got the string "x"`],
  ];
  for (const [codec, j, message] of bad) {
    for (const decode of [(x: unknown) => codec.decode(x), (x: unknown) => rt.decodeIterative(codec, x)]) {
      assert.throws(() => decode(j), (e: unknown) => {
        assert.ok(e instanceof rt.DecodeError);
        assert.equal(e.message, message);
        return true;
      }, JSON.stringify(j));
    }
  }
});

// Nesting deeper than the call stack (TS audit #9): a decoder that runs out
// of stack throws a DecodeError, an encoder a RangeError that says why,
// never the host's "Maximum call stack size exceeded".
test("nesting deeper than the call stack is a DecodeError, not a stack overflow", () => {
  // a host codec built with rt.codec that recurses on the host's stack:
  // `n` nested one-element arrays around null
  const nest: rt.Codec<number> = rt.codec({
    encode: (n) => n === 0 ? null : [nest.encode(n - 1)],
    decode: (j, path) => j === null ? 0 :
      Array.isArray(j) && j.length === 1 ? 1 + nest.decode(j[0], `${path}[0]`) : rt.unitCodec.decode(j, path) ?? 0,
  });
  const k = 100_000;
  const hostile = JSON.parse("[".repeat(k) + "null" + "]".repeat(k)) as unknown;
  const deep = (e: unknown) => e instanceof rt.DecodeError && e.path === "$" && e.message === "$: nested too deeply";
  assert.throws(() => nest.decode(hostile), deep);
  assert.throws(() => rt.listCodec(nest).decode([hostile]), (e) => e instanceof rt.DecodeError && /nested too deeply/.test(e.message));
  assert.throws(() => nest.encode(k), (e) => e instanceof RangeError && /nested too deeply to encode/.test(e.message));
  // the codec still works afterwards
  assert.equal(nest.decode([[null]]), 2);
  // a generated codec given a hostile chain 100,000 deep, malformed at the
  // bottom: decoded on the work stack down to the bottom, reported there
  const d = 100_000;
  const chain = JSON.parse('{"tag":"link","n":"0","next":'.repeat(d) + '"x"' + "}".repeat(d)) as unknown;
  const atBottom = (e: unknown) => e instanceof rt.DecodeError && e.path === "$" + ".next".repeat(d) &&
    e.message.endsWith(`: expected a Chain (an object with a "tag"), got the string "x"`);
  assert.throws(() => ChainCodec.decode(chain), atBottom);
  assert.throws(() => decodeChain(chain), atBottom);
  assert.throws(() => rt.listCodec(ChainCodec).decode([chain]), (e) => e instanceof rt.DecodeError && e.path.startsWith("$[0].next.next"));
});

// Deep values computed by Lean (tests/vectors/DeepCodecs.lean): a Tree
// nested through List and a Chain through Option, 1,000 deep with Lean's
// JSON, and 100,000 deep with its length and FNV-1a hash (TS audit #9).
interface DeepVector { kind: string; args: string[]; json?: string; bytes?: number; fnv1a?: number }
const deepVectors: DeepVector[] = JSON.parse(
  readFileSync(new URL("../vectors/deepcodecs.json", import.meta.url), "utf8"));
// The values are Lean's `Tree.path n` and `Chain.down n` (Fixtures/Trees.lean),
// built here by a loop: the generated functions recurse once per level, past
// the JavaScript stack at 100,000 (docs/limitations.md, "Recursion depth").
// The codecs are what is tested; Lean's JSON (or its hash) checks the value.
function treePath(n: bigint): Tree {
  let t: Tree = { tag: "node", label: "end", children: [] };
  for (let i = 0n; i < n; i++) t = { tag: "node", label: String(i), children: [t] };
  return t;
}
function chainDown(n: bigint): Chain {
  let c: Chain = { tag: "link", n: 0n, next: null };
  for (let i = 1n; i <= n; i++) c = { tag: "link", n: i, next: c };
  return c;
}
const deepKinds: Record<string, (n: bigint) => Case> = {
  "trees.path": (n) => c(TreeCodec, treePath(n)),
  "trees.chain": (n) => c(ChainCodec, chainDown(n)),
};

/** `same` without recursion, for values deeper than the call stack (no maps). */
function sameDeep(a: unknown, b: unknown): boolean {
  const todo: [unknown, unknown][] = [[a, b]];
  for (let p = todo.pop(); p !== undefined; p = todo.pop()) {
    const [x, y] = p;
    if (typeof x !== "object" || x === null || typeof y !== "object" || y === null) {
      if (x !== y) return false;
      continue;
    }
    if (Array.isArray(x) !== Array.isArray(y)) return false;
    const kx = Object.keys(x).sort(); const ky = Object.keys(y).sort();
    if (kx.join("\0") !== ky.join("\0")) return false;
    for (const k of kx) todo.push([(x as Record<string, unknown>)[k], (y as Record<string, unknown>)[k]]);
  }
  return true;
}

/** 32-bit FNV-1a of the UTF-8 bytes of `s`, as DeepCodecs.lean computes it. */
function fnv1a(s: string): number {
  let h = 2166136261;
  for (const b of new TextEncoder().encode(s)) h = Math.imul(h ^ b, 16777619) >>> 0;
  return h;
}

test(`deep values: the codecs agree with Lean on ${deepVectors.length} values up to 100,000 deep`, () => {
  assert.deepEqual([...new Set(deepVectors.map((v) => v.kind))].sort(), Object.keys(deepKinds).sort());
  for (const v of deepVectors) {
    const { codec, value } = deepKinds[v.kind]!(BigInt(v.args[0]!));
    const label = `${v.kind} ${v.args.join(" ")}`;
    // JSON.stringify runs out of stack at 100,000 deep (Node 24): rt.stringifyJson
    const text = rt.stringifyJson(codec.encode(value));
    if (v.json !== undefined) {
      assert.equal(text, v.json, `${label}: encode differs`);
      assert.equal(rt.stringifyJson(rt.encodeIterative(codec, value)), v.json, `${label}: encodeIterative differs`);
      assert.ok(sameDeep(rt.decodeIterative(codec, JSON.parse(v.json)), value), `${label}: decodeIterative differs`);
    } else {
      assert.equal(new TextEncoder().encode(text).length, v.bytes, `${label}: encoded length differs`);
      assert.equal(fnv1a(text), v.fnv1a, `${label}: encoded text differs (FNV-1a)`);
    }
    // `text` is Lean's (above): decode it, and encode the result back
    const back = codec.decode(JSON.parse(text));
    assert.ok(sameDeep(back, value), `${label}: decode(Lean's JSON) differs`);
    assert.equal(rt.stringifyJson(codec.encode(back)), text, `${label}: encode ∘ decode differs`);
  }
});
