// `node conform.mjs <dump dir> <cases.json>`: the calls `leanto-target-ts-conform`
// drew, made in node on the printed TypeScript, against what the evaluator of the
// syntax tree (Correctness/Target/TS/Sem.lean) returned for the same arguments.
// A case whose function is not exported, or on which the tree evaluator faults, is
// counted and not compared.
import fs from "node:fs";
import path from "node:path";

const [dir, casesFile] = process.argv.slice(2);
const dec = j => {
  if ("big" in j) return BigInt(j.big);
  if ("num" in j) return Number(j.num);
  if ("bool" in j) return j.bool;
  if ("str" in j) return j.str;
  if ("undef" in j) return undefined;
  if ("null" in j) return null;
  if ("arr" in j) return j.arr.map(dec);
  if ("obj" in j) {
    const o = j.tag === null ? {} : { tag: j.tag };
    for (const [k, x] of j.obj) o[k] = dec(x);
    return o;
  }
  throw new Error("cannot decode " + JSON.stringify(j));
};
const enc = v => {
  if (typeof v === "bigint") return { big: v.toString() };
  if (typeof v === "number") return { num: String(v) };
  if (typeof v === "boolean") return { bool: v };
  if (typeof v === "string") return { str: v };
  if (v === undefined) return { undef: true };
  if (v === null) return { null: true };
  if (Array.isArray(v)) return { arr: v.map(enc) };
  const { tag, ...rest } = v;
  return { obj: Object.entries(rest).map(([k, x]) => [k, enc(x)]), tag: tag === undefined ? null : tag };
};
const canon = x => JSON.stringify(x);
// a chain of cons cells as the array of its elements (the tree evaluator's results are
// normalized the same way: Rep relates a list to either form)
const isCell = v => v !== null && typeof v === "object" && !Array.isArray(v) &&
  ((v.tag === "nil" && Object.keys(v).length === 1) ||
   (v.tag === "cons" && Object.keys(v).length === 3 && "head" in v && "tail" in v));
const norm = v => {
  if (Array.isArray(v)) return v.map(norm);
  if (isCell(v)) { const out = []; for (let c = v; c.tag === "cons"; c = c.tail) out.push(norm(c.head)); return out; }
  if (v !== null && typeof v === "object") { const o = {}; for (const [k, x] of Object.entries(v)) o[k] = norm(x); return o; }
  return v;
};

const mods = new Map();
let n = 0, agree = 0, notExported = 0, treeFault = 0, nodeThrew = 0;
const bad = [];
for (const c of JSON.parse(fs.readFileSync(casesFile, "utf8"))) {
  if (c.ts === null) { treeFault++; continue; }
  let m = mods.get(c.file);
  if (!m) { m = await import(path.resolve(dir, c.file)); mods.set(c.file, m); }
  const f = m[c.name];
  if (typeof f !== "function") { notExported++; continue; }
  n++;
  let got;
  try { got = enc(norm(f(...c.args.map(dec)))); }
  catch (e) { nodeThrew++; bad.push(`${c.ir} ${canon(c.args)}: node threw ${e}, the tree evaluator returned ${canon(c.ts)}`); continue; }
  if (canon(got) === canon(c.ts)) agree++;
  else bad.push(`${c.ir} ${canon(c.args)}: node ${canon(got)}, tree evaluator ${canon(c.ts)}`);
}
console.log(`${n} calls compared in node: ${agree} agree, ${bad.length} differ; ${notExported} not exported (not called), ${treeFault} where the tree evaluator faults (not compared)`);
for (const b of bad.slice(0, 20)) console.log("DIFFER " + b);
process.exit(bad.length === 0 && n > 0 ? 0 : 1);
