import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import * as ops from "../../.lake/ts-new/ops.ts"; import * as cart from "../../.lake/ts-new/cart.ts";
const list = (xs: any[]) => xs.reduceRight((tail, head) => ({ head, tail }), null);
const N = (s: any) => Number(s), B = (s: any) => BigInt(s), id = (s: any) => s;
const L = (xs: any[]) => xs.map(B);
// a map from Lean's entries: values are added to 0, so each is inserted as it is
const map = (m: any[]) => m.reduce((t, [k, v]) => ops.stock(t, k, B(v)), null);
const churn = (k: number) => {
  let m: any = null;
  for (let i = 0; i < 200; i++) m = ops.stock(m, String(i * k % 211), BigInt(i + 1));
  for (let i = 0; i < 100; i++) m = ops.remove(m, String(i * k % 211));
  return m;
};
const A: Record<string, ((x: any) => any)[]> = { nats: [B, B], ints: [B, B], intConv: [B, B], u8: [N, N], u16: [N, N], u32: [N, N], u64: [B, B], uConv: [N, B],
  strs: [id, id], initials: [id], text: [id, id], splits: [id, id], json: [id], checked: [L, B], depth: [id], narrow: [B], digits: [id], total: [B], shift: [N], arrs: [x => x.map(B), B, B], noNats: [], sumDown: [B, B], bigSum: [], mulN53: [B, B], addN53: [B, B], mulI53: [B, B], cmp53: [B, B], bigMap: [], bigFilter: [], bigFoldr: [], bigAppend: [], bigFlatMap: [], bigSumR: [], bigDblR: [], bigFilterR: [], bigIdsR: [], bigStock: [B], churn: [N], stockUp: [id], notes: [id], lists: [L, L], arrays: [x => x.map(B)], slices: [x => x.map(B), x => x.map(B), B, B], stock: [map, id, B], stockTotal: [map],
  subtotal: [xs => xs.map((x: any) => ({ unitCents: B(x.unitCents), qty: B(x.qty) }))], tierPct: [id] };
const arr = (l: any) => { const r = []; for (; l !== null; l = l.tail) r.push(l.head); return r; };
const out = (v: any): any => v !== null && v.head !== undefined ? arr(v).map(out) : v !== null && v.size !== undefined ? out(ops.stockList(v)) : typeof v === "bigint" || typeof v === "number" ? String(v) : Array.isArray(v) ? v.map(out) : v !== null && typeof v === "object" ? Object.fromEntries(Object.entries(v).map(([k, x]) => [k, out(x)])) : v;
// an empty list is null here and [] in Lean's JSON
const e = (v: any): any => Array.isArray(v) ? (v.length === 0 ? null : v.map(e)) : v;
const rows = JSON.parse(readFileSync(process.argv[2]!, "utf8")); let bad = 0; const used = new Set();
for (const [f, args, want] of rows) {
  const got = out((f === "churn" ? churn : (ops as any)[f] ?? (cart as any)[f])(...args.map((a: any, i: number) => A[f]![i]!(a)))); used.add(f);
  if (!isDeepStrictEqual(e(got), e(want)) && bad++ < 8) console.log("DIFF", f, JSON.stringify(args), "got", JSON.stringify(got), "Lean", JSON.stringify(want));
}
console.log(`${rows.length - bad} of ${rows.length} agree with Lean, ${used.size} functions`);
if (bad > 0) process.exit(1);
