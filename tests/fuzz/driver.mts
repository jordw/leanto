// Differential fuzz driver (TypeScript): reads cases_with_want.jsonl,
// calls the generated functions with host-decoded arguments, compares
// encoded results with Lean's answers (from `leanto eval`).
import { readFileSync } from "node:fs";

const [pricingPath, billingPath, casesPath] = process.argv.slice(2);
const pricing: any = await import(pricingPath);
const billing: any = await import(billingPath);
const F: Record<string, (m: any) => any> = {
  basisPoints: (a) => (x: any, y: any) => pricing.basisPoints(x, y),
  allocate: (a) => (x: any, y: any) => pricing.allocate(x, y),
  instalments: (a) => (x: any, y: any) => pricing.instalments(x, y),
  isLeap: (a) => (x: any) => billing.isLeap(x),
  daysInMonth: (a) => (x: any, y: any) => billing.daysInMonth(x, y),
  parseDigits: (a) => (x: any) => billing.parseDigits(x),
};
const N = (s: any) => BigInt(s);
// Host twins (Leanto/Frontend/HostTwin.lean): exported functions take and
// return host arrays where Lean has lists, so allocate's weights and
// result (and instalments' result) are plain bigint arrays here.
const decode: Record<string, (v: any) => any> = {
  basisPoints: (a) => a.map(N), allocate: (a) => [N(a[0]), a[1].map(N)], instalments: (a) => a.map(N),
  isLeap: (a) => a.map(N), daysInMonth: (a) => a.map(N), parseDigits: (a) => a,
};
const encode = (v: any): any =>
  typeof v === "bigint" ? String(v) : v === null ? null :
  Array.isArray(v) ? v.map(encode) : v;
let bad = 0, n = 0;
for (const line of readFileSync(casesPath, "utf8").trim().split("\n")) {
  if (!line) continue;
  const c = JSON.parse(line); n++;
  const raw = F[c.fn](null)(...decode[c.fn](c.args));
  const got = encode(raw);
  if (JSON.stringify(got) !== JSON.stringify(c.want)) {
    bad++;
    if (bad <= 5) console.log("DIFF", c.fn, JSON.stringify(c.args), "got", JSON.stringify(got), "Lean", JSON.stringify(c.want));
  }
}
console.log(`fuzz-ts: ${n - bad} of ${n} agree with Lean`);
if (bad) process.exit(1);
