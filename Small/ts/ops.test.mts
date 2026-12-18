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
  strs: [id, id], initials: [id], text: [id, id], splits: [id, id], json: [id], checked: [L, B], depth: [id], narrow: [B], digits: [id], total: [B], shift: [N], arrs: [x => x.map(B), B, B], noNats: [], sumDown: [B, B], bigSum: [], mulN53: [B, B], addN53: [B, B], mulI53: [B, B], cmp53: [B, B], bigMap: [], bigFilter: [], bigFoldr: [], bigAppend: [], bigFlatMap: [], bigSumR: [], bigDblR: [], bigFilterR: [], bigIdsR: [], bigCountR: [], bigPickR: [], bigStock: [B], churn: [N], stockUp: [id], notes: [id], lists: [L, L], arrays: [x => x.map(B)], slices: [x => x.map(B), x => x.map(B), B, B], stock: [map, id, B], stockTotal: [map],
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
// Lists fixture (records with list fields, options of lists, tuples in
// lists) against Lean's answers: the wrappers are trusted code, this is
// their only check.
{
  const t = (ops as any).totalBag, b = (ops as any).bagOf, s = (ops as any).shifted, o = (ops as any).sumOpt;
  if (t({ items: [1n, 2n, 3n], label: "x" }) !== 6n) throw new Error("totalBag");
  if (t({ items: [], label: "" }) !== 0n) throw new Error("totalBag empty");
  const bag = b([4n, 5n], "y");
  if (bag.label !== "y" || bag.items.length !== 2 || bag.items[0] !== 4n || bag.items[1] !== 5n) throw new Error("bagOf");
  if (JSON.stringify(s([[10n, [1n, 2n]], [100n, [3n]]])) !== JSON.stringify([11n, 12n, 103n])) throw new Error("shifted");
  if (s([]).length !== 0) throw new Error("shifted empty");
  if (o([1n, 2n]) !== 3n || o(null) !== 0n) throw new Error("sumOpt");
  const cz = (ops as any).cmdSize, co = (ops as any).cmdOf, io = (ops as any).innerOf, wc = (ops as any).wrapCmd, ct = (ops as any).cmdTotal;
  if (cz({ tag: "login", sessions: ["a", "b"] }) !== 2n) throw new Error("cmdSize login some");
  if (cz({ tag: "login", sessions: null }) !== 0n) throw new Error("cmdSize login none");
  if (cz({ tag: "ping" }) !== 1n) throw new Error("cmdSize ping");
  if (cz({ tag: "store", inner: { tags: ["x", "y"], n: 2n } }) !== 4n) throw new Error("cmdSize store");
  if (JSON.stringify(co(0n)) !== JSON.stringify({ tag: "ping" })) throw new Error("cmdOf 0");
  if (JSON.stringify(co(5n)) !== JSON.stringify({ tag: "login", sessions: ["a", "b"] })) throw new Error("cmdOf 5");
  if (JSON.stringify(io(["t"], 3n)) !== JSON.stringify({ tags: ["t"], n: 3n })) throw new Error("innerOf");
  if (JSON.stringify(wc({ tags: ["x"], n: 2n })) !== JSON.stringify({ tag: "store", inner: { tags: ["x"], n: 2n } })) throw new Error("wrapCmd");
  if (ct({ tag: "ping" }) !== 4n) throw new Error("cmdTotal");
}
console.log(`${rows.length - bad} of ${rows.length} agree with Lean, ${used.size} functions`);
if (bad > 0) process.exit(1);
