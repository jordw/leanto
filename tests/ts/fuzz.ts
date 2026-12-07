// The differential fuzzer's TypeScript driver (tests/fuzz/README.md): reads
// cases (one JSON object per line: id, probe, input) from the file named by
// its argument and prints one result per line: the probe's output encoded by
// the generated codec, `reject` when the input does not decode (a
// DecodeError, or JSON.parse's SyntaxError), or `crash` for anything else.
// bin/fuzz compares the results with Lean's. Not a test file (`node --test`
// runs *.test.ts only).
import { readFileSync, writeSync } from "node:fs";
import * as rt from "./gen/runtime.ts";
import * as F from "./gen/Fixtures/Fuzz.ts";
import * as C from "./gen/Fixtures/Fuzz.codec.ts";

/** A probe: decode its input, run it, encode its output. */
type Probe = (text: string) => () => string;

function probe<I, O>(inC: rt.Codec<I>, f: (x: I) => O, outC: rt.Codec<O>): Probe {
  return (text) => {
    const x = inC.decode(rt.parseJson(text));
    // rt.stringifyJson: Node's JSON.stringify overflows on deep values
    // (about 4,000 levels of a tree), which the codecs handle at any depth
    return () => rt.stringifyJson(outC.encode(f(x)));
  };
}

const probes: Record<string, Probe> = {
  natProbe: probe(C.NatInCodec, F.natProbe, C.NatOutCodec),
  intProbe: probe(C.IntInCodec, F.intProbe, C.IntOutCodec),
  uintProbe: probe(C.UInCodec, F.uintProbe, C.UOutCodec),
  sintProbe: probe(C.SInCodec, F.sintProbe, C.SOutCodec),
  optProbe: probe(C.OptInCodec, F.optProbe, C.OptOutCodec),
  charProbe: probe(C.CharInCodec, F.charProbe, C.CharOutCodec),
  strProbe: probe(C.StrInCodec, F.strProbe, C.StrOutCodec),
  strsProbe: probe(C.OpInCodec, F.strsProbe, C.TextCodec),
  posProbe: probe(C.OpInCodec, F.posProbe, C.TextCodec),
  casesProbe: probe(C.OpInCodec, F.casesProbe, C.TextCodec),
  listProbe: probe(C.ListInCodec, F.listProbe, C.ListOutCodec),
  mapProbe: probe(C.MapInCodec, F.mapProbe, C.MapOutCodec),
  aliasProbe: probe(C.AliasInCodec, F.aliasProbe, C.MachCodec),
  echoRec: probe(C.RecCodec, F.echoRec, C.RecCodec),
  echoTree: probe(C.TreeInCodec, F.echoTree, C.TreeInCodec),
  treeSummary: probe(C.TreeInCodec, F.treeSummary, C.TreeStatsCodec),
  floatProbe: probe(C.FloatInCodec, F.floatProbe, C.FloatOutCodec),
};

function errText(e: unknown): string {
  return e instanceof Error ? `${e.name}: ${e.message}` : String(e);
}

function runCase(c: F.FuzzCase): F.FuzzResult {
  const p = probes[c.probe];
  if (p === undefined) return { id: c.id, kind: "crash", text: `no probe ${c.probe}` };
  let run: () => string;
  try {
    run = p(c.input);
  } catch (e) {
    const reject = e instanceof rt.DecodeError || e instanceof SyntaxError;
    return { id: c.id, kind: reject ? "reject" : "crash", text: (reject ? "" : "decoding: ") + errText(e) };
  }
  try {
    return { id: c.id, kind: "ok", text: run() };
  } catch (e) {
    return { id: c.id, kind: "crash", text: errText(e) };
  }
}

const file = process.argv[2];
if (file === undefined) throw new Error("usage: node tests/ts/fuzz.ts <cases.jsonl>");
for (const line of readFileSync(file, "utf8").split("\n")) {
  if (line === "") continue;
  const r = runCase(C.FuzzCaseCodec.decode(JSON.parse(line)));
  // synchronous, so a later crash of the process leaves every earlier result written
  writeSync(1, JSON.stringify(C.FuzzResultCodec.encode(r)) + "\n");
}
