// Corpus harness for generated TypeScript: node ts.mjs <generated .ts file> <job.json>
// The job gives the Lean function name, its IR parameter/result types and the
// cases (arguments and Lean's result, JSON as in docs/design.md §3.5). Prints one JSON
// array: per case {"got": <result encoded as JSON>} or {"error": "<message>"}.
import { readFileSync } from "node:fs";

// `Float` (a JS `number`) as its IEEE-754 bits, and back (the codecs encode
// a Float as "0x" + the 16 hex digits of its bits, docs/design.md §3.5).
const f64Buf = new ArrayBuffer(8);
const f64View = new DataView(f64Buf);
// the codecs' decode: a NaN is Lean's one canonical NaN (0x7ff8000000000000),
// whatever payload the JSON bits carried (Lean's decoder canonicalises). The
// bits are built here, not from a module constant, so this runs at load.
function f64FromBits(bits) {
  f64View.setBigUint64(0, BigInt(bits));
  const x = f64View.getFloat64(0);
  if (!Number.isNaN(x)) return x;
  f64View.setBigUint64(0, 0x7ff8000000000000n);
  return f64View.getFloat64(0);
}
function f64ToBits(x) { f64View.setFloat64(0, x); return f64View.getBigUint64(0); }
import { pathToFileURL } from "node:url";

const [file, jobFile] = process.argv.slice(2);
const job = JSON.parse(readFileSync(jobFile, "utf8"));
const src = readFileSync(file, "utf8");
const esc = job.fn.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const m = src.match(new RegExp("/\\*\\* Lean: `" + esc + "`[^\\n]*\\*/\\nexport function (\\w+)"));
if (!m) { console.log(JSON.stringify({ fatal: `no generated function for ${job.fn}` })); process.exit(0); }
const mod = await import(pathToFileURL(file).href);
const f = mod[m[1]];

const k = (t) => (typeof t === "string" ? t : t.k);
function dec(t, j) {
  switch (k(t)) {
    case "nat": case "int": case "uint": return BigInt(j);
    case "float": return f64FromBits(BigInt(j));
    case "bool": case "string": case "char": return j;
    case "unit": return undefined;
    case "list": case "array": return j.map((x) => dec(t.of, x));
    case "option": return j === null ? null : dec(t.of, j);
    case "prod": return [dec(t.fst, j[0]), dec(t.snd, j[1])];
  }
  throw new Error(`cannot decode ${JSON.stringify(t)}`);
}
function enc(t, v) {
  switch (k(t)) {
    case "nat": case "int": case "uint":
      if (typeof v !== "bigint") throw new Error(`expected bigint, got ${typeof v} ${String(v)}`);
      return v.toString();
    case "bool": case "string": return v;
    case "char":
      if (typeof v !== "string" || [...v].length !== 1) throw new Error(`expected a one-code-point string, got ${String(v)}`);
      return v;
    case "float":
      if (typeof v !== "number") throw new Error(`expected a number, got ${typeof v} ${String(v)}`);
      return "0x" + f64ToBits(v).toString(16).padStart(16, "0");
    case "unit": return null;
    case "list": case "array": return Array.from(v, (x) => enc(t.of, x));
    case "option": return v === null || v === undefined ? null : enc(t.of, v);
    case "prod": return [enc(t.fst, v[0]), enc(t.snd, v[1])];
  }
  throw new Error(`cannot encode ${JSON.stringify(t)}`);
}
const out = job.cases.map((c) => {
  try {
    return { got: enc(job.ret, f(...c.args.map((a, i) => dec(job.params[i], a)))) };
  } catch (e) {
    return { error: String(e?.stack ?? e).split("\n").slice(0, 3).join(" | ") };
  }
});
console.log(JSON.stringify(out));
