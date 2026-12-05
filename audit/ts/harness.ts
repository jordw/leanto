// Differential harness for the audit probes: every case in
// probe/expected/<Module>.jsonl was computed by Lean (Probe.Common.case);
// the generated function runs on the decoded arguments and its result,
// encoded with the codec given here, must be the same JSON as Lean's.
import { readFileSync } from "node:fs";
import * as rt from "./probe/out/ts/runtime.ts";

export type Entry = { args: rt.Codec<any>[]; r: rt.Codec<any>; fn: (...a: any[]) => unknown };
type Case = { f: string; args: unknown[]; r: unknown };

export const n = rt.natCodec, i = rt.intCodec, s = rt.stringCodec, b = rt.boolCodec, c = rt.charCodec;
export const u = (bits: number) => rt.uintCodec(bits);
export const plain: rt.Codec<any> = { encode: (v) => v, decode: (j) => j };

/** Runs every case of `module`; returns the mismatches (and prints them). */
export function check(module: string, table: Record<string, Entry>, opts: { quiet?: boolean } = {}): string[] {
  const lines = readFileSync(new URL(`./probe/expected/${module}.jsonl`, import.meta.url), "utf8").split("\n").filter((l) => l);
  const bad: string[] = [];
  const seen = new Map<string, number>();
  let ran = 0;
  for (const line of lines) {
    const k = JSON.parse(line) as Case;
    const e = table[k.f];
    if (e === undefined) continue;
    ran++;
    let got: string;
    try {
      const args = k.args.map((a, ix) => e.args[ix]!.decode(a));
      got = JSON.stringify(e.r.encode(e.fn(...args))); } catch (err) { got = `THREW ${(err as Error).name}: ${(err as Error).message.slice(0, 80)}`; }
    const want = JSON.stringify(k.r);
    if (got !== want) {
      const msg = `${module}.${k.f}(${k.args.map((a) => JSON.stringify(a)).join(", ")}): Lean ${want}, TS ${got}`;
      bad.push(msg);
      seen.set(k.f, (seen.get(k.f) ?? 0) + 1);
      if (!opts.quiet && seen.get(k.f)! <= 4) console.log("MISMATCH " + msg);
    }
  }
  console.log(`${module}: ${ran} cases, ${bad.length} mismatches${bad.length ? " in " + [...seen].map(([f, c]) => `${f} (${c})`).join(", ") : ""}`);
  return bad;
}
