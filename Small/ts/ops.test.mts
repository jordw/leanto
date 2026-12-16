import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import * as ops from "../../.lake/ts-new/ops.ts"; import * as cart from "../../.lake/ts-new/cart.ts";
const list = (xs: any[]) => xs.reduceRight((tail, head) => ({ head, tail }), null);
const N = (s: any) => Number(s), B = (s: any) => BigInt(s), id = (s: any) => s;
const map = (m: any[]) => m.map(([k, v]) => [k, B(v)]);
const A: Record<string, ((x: any) => any)[]> = { nats: [B, B], ints: [B, B], intConv: [B, B], u8: [N, N], u16: [N, N], u32: [N, N], u64: [B, B], uConv: [N, B],
  strs: [id, id], initials: [list], digits: [id], total: [B], shift: [N], arrs: [x => x.map(B), B, B], noNats: [], noStock: [], stock: [map, id, B], stockTotal: [map],
  subtotal: [xs => list(xs.map((x: any) => ({ unitCents: B(x.unitCents), qty: B(x.qty) })))], tierPct: [id] };
const out = (v: any): any => typeof v === "bigint" || typeof v === "number" ? String(v) : Array.isArray(v) ? v.map(out) : v;
const rows = JSON.parse(readFileSync(process.argv[2]!, "utf8")); let bad = 0; const used = new Set();
for (const [f, args, want] of rows) {
  const got = out(((ops as any)[f] ?? (cart as any)[f])(...args.map((a: any, i: number) => A[f]![i]!(a)))); used.add(f);
  if (!isDeepStrictEqual(got, want) && bad++ < 8) console.log("DIFF", f, JSON.stringify(args), "got", JSON.stringify(got), "Lean", JSON.stringify(want));
}
console.log(`${rows.length - bad} of ${rows.length} agree with Lean, ${used.size} functions`);
if (bad > 0) process.exit(1);
