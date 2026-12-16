// The samples' generated TypeScript against Lean's answers (Small/SampleVectors.lean).
import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import * as money from "../../.lake/ts-new/money.ts"; import * as semver from "../../.lake/ts-new/semver.ts";
import * as validators from "../../.lake/ts-new/validators.ts"; import * as flags from "../../.lake/ts-new/flags.ts"; import * as consent from "../../.lake/ts-new/consent.ts";
import * as paxos from "../../.lake/ts-new/paxos.ts"; import * as orset from "../../.lake/ts-new/orset.ts"; import * as raft from "../../.lake/ts-new/raft.ts";
const { rows, runs } = JSON.parse(readFileSync(process.argv[2]!, "utf8"));
const V = (s: string) => semver.Version_parse(s)!;
const F: Record<string, (...a: any[]) => any> = {
  parse: s => money.parse(s), format: n => money.format(BigInt(n)),
  roundTrip: s => { const v = semver.Version_parse(s); return v === null ? null : semver.Version_toString(v); },
  compare: (a, b) => semver.Version_compare(V(a), V(b)), satisfies: (r, v) => semver.satisfies(r, V(v)),
  luhnValid: s => validators.luhnValid(s), luhnCheckDigit: s => validators.luhnCheckDigit(s), ibanValid: s => validators.ibanValid(s),
  fnv1a: s => flags.fnv1a(s), bucket: (f, u) => flags.bucket(f, u), inRollout: (f, u, p) => flags.inRollout(f, u, BigInt(p)),
  ...Object.fromEntries((["convertCents", "percentOf", "splitCharge", "chargeRemainder", "centsAdd", "roundDiv"] as const).map(f => [f, (a, b) => money[f](BigInt(a), BigInt(b))])),
  ledgerBalance: cs => money.ledgerBalance(cs.reduceRight((tail: any, c: string) => ({ head: BigInt(c), tail }), null)),
  ...Object.fromEntries((["fitsI8", "fitsI16", "fitsI32"] as const).map(f => [f, v => validators[f](BigInt(v))])),
  ...Object.fromEntries((["parseInt64", "parseI8", "parseI16", "parseI32", "wireCount", "byteChecksum"] as const).map(f => [f, s => validators[f](s)])),
  frameValid: (c, k, p) => validators.frameValid(BigInt(c), BigInt(k), p),
  paxos: (...a) => { const [size, dropPct, timeoutPct, seed, steps] = a.map(BigInt) as any; const c = paxos.simulate({ size, dropPct, timeoutPct }, seed, steps);
    return [arr(paxos.Cluster_chosen(c)), paxos.Cluster_agrees(c), c.steps, c.delivered, c.dropped, arr(c.inflight).length, c.seed]; },
  orset: (n, ops: any) => orset.run(BigInt(n as any), (ops as any[]).reduceRight((tail, [k, a, b, e]) => ({ head: k === 0 || k === "0" ? { tag: "add", replica: BigInt(a), elem: e }
      : k === 1 || k === "1" ? { tag: "remove", replica: BigInt(a), elem: e } : { tag: "merge", dst: BigInt(a), src: BigInt(b) }, tail }), null) as any)
    .map(r => [arr(orset.elements(orset.State_elements(r.state))), r.state.adds.tree?.size ?? 0n, r.state.removed.tree?.size ?? 0n, orset.State_contains(r.state, "e3")]),
  raft: (...a) => { const [size, dropPct, seed, steps] = a.map(BigInt) as any;
    const c = raft.simulate({ size, timeoutPct: 4n, heartbeatPct: 12n, clientPct: 6n, crashPct: 2n, partitionPct: 2n, dropPct, dupPct: 5n }, seed, steps);
    return [arr(raft.Cluster_leaders(c)), c.committed.map(e => [e.term, e.cmd]), c.nodes.map(n => [n.currentTerm, n.log.length, n.commitIndex]), raft.Cluster_electionSafety(c), raft.Cluster_logMatching(c),
      raft.Cluster_stateMachineSafety(c), raft.Cluster_leaderCompleteness(c), c.delivered, c.dropped, c.duplicated, c.crashes, c.partitions, c.requests, c.seed]; } };
function arr(l: any): any[] { const r = []; for (; l !== null; l = l.tail) r.push(l.head); return r; }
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
