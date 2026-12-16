// The samples' generated TypeScript against Lean's answers (Small/SampleVectors.lean).
import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import * as money from "../../.lake/ts-new/money.ts"; import * as semver from "../../.lake/ts-new/semver.ts";
import * as validators from "../../.lake/ts-new/validators.ts"; import * as flags from "../../.lake/ts-new/flags.ts"; import * as consent from "../../.lake/ts-new/consent.ts";
const { rows, runs } = JSON.parse(readFileSync(process.argv[2]!, "utf8"));
const V = (s: string) => semver.Version_parse(s)!;
const F: Record<string, (...a: any[]) => any> = {
  parse: s => money.parse(s), format: n => money.format(BigInt(n)),
  roundTrip: s => { const v = semver.Version_parse(s); return v === null ? null : semver.Version_toString(v); },
  compare: (a, b) => semver.Version_compare(V(a), V(b)), satisfies: (r, v) => semver.satisfies(r, V(v)),
  luhnValid: s => validators.luhnValid(s), luhnCheckDigit: s => validators.luhnCheckDigit(s), ibanValid: s => validators.ibanValid(s),
  fnv1a: s => flags.fnv1a(s), bucket: (f, u) => flags.bucket(f, u), inRollout: (f, u, p) => flags.inRollout(f, u, BigInt(p)) };
// what Lean's JSON has for a value: numbers as strings, lists as arrays
const out = (v: any): any => {
  if (typeof v === "bigint" || typeof v === "number") return String(v);
  if (v === null || typeof v !== "object") return v;
  if (Array.isArray(v)) return v.map(out);
  if ("head" in v) { const r = []; for (let l = v; l !== null; l = l.tail) r.push(out(l.head)); return r; }
  return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, k === "evidence" && x === null ? [] : out(x)]));
};
const nats = new Set(["amount", "now", "requestedAt", "expiresAt", "lowMax", "mediumMax"]);
const into = (v: any): any => v === null || typeof v !== "object" ? v :
  Object.fromEntries(Object.entries(v).map(([k, x]) => [k, nats.has(k) ? BigInt(x as string) : into(x)]));
let n = 0, bad = 0;
const check = (what: string, got: any, want: any) => { n++; if (!isDeepStrictEqual(got, want) && bad++ < 5) console.log("DIFF", what, "\n got", JSON.stringify(got), "\nLean", JSON.stringify(want)); };
for (const [f, args, want] of rows) check(`${f} ${JSON.stringify(args)}`, out(F[f]!(...args)), want);
const seen = new Set<string>();
for (const { request, responses, steps } of runs) {
  let s: any = consent.start(into(request)); let i = 0;
  for (const want of steps) { check("consent", out(s), want); seen.add(want.request?.tag ?? "done"); if (s.tag === "done" || i === responses.length) break; s = consent.resume(s.state, into(responses[i++])); }
}
console.log(`${n - bad} of ${n} sample answers agree with Lean; consent asked for: ${[...seen].join(", ")}`);
if (bad > 0) process.exit(1);
