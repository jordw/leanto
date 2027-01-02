// What TypeScript's printer writes (tests/printer/TS.lean), against TypeScript's own parser, and run.
//   lean --run TS.lean <part> | node check.mts <typescript package> <part>
import { createRequire } from "node:module";
import { converter } from "../../fixtures/small/ts/tree.mts";
import { fileConverter } from "./file.mts";
const ts = createRequire(import.meta.url)(process.argv[2]!);
const part = process.argv[3]!;
const { block } = converter(ts, true);
const declarations = fileConverter(ts, block);

// what TypeScript finds in a function's body or a whole file, or why it takes the text for no such thing
const parsed = (text: string, kind?: string): { tree?: string; why?: string } => {
  const file = ts.createSourceFile("f.ts", text, ts.ScriptTarget.ESNext, true);
  const [d] = file.parseDiagnostics;
  if (d) return { why: `${d.messageText} at: ${JSON.stringify(text.slice(Math.max(0, d.start - 60), d.start + 40))}` };
  if (kind === "file") return { tree: JSON.stringify(declarations(file)) };
  const [f, more] = file.statements;
  if (more || f?.kind !== ts.SyntaxKind.FunctionDeclaration) return { why: "not one function" };
  return { tree: JSON.stringify(block(f.body)) };
};
const ran = (text: string, args: number[][]): any => {
  const value = new Function(`"use strict";\n${text}\nreturn f;`)()(...args.map((a) => String.fromCodePoint(...a)));
  if (typeof value === "string") return { str: [...value].map((c) => c.codePointAt(0)) };
  // (BigInt of a number is the number that it is)
  return typeof value === "bigint" ? { big: String(value) } : { num: String(BigInt(value)) };
};
// why the line's text is not the line's tree, if it is not
const wrong = (l: any): string | undefined => {
  const p = parsed(l.text, l.kind);
  if (p.why !== undefined) return p.why;
  if (p.tree !== JSON.stringify(l.tree)) return `another tree: ${p.tree}`;
  if (l.value === undefined) return;
  let value: string;
  try { value = JSON.stringify(ran(l.text, l.args)); } catch (e) { return `running it: ${e}`; }
  if (value !== JSON.stringify(l.value)) return `running it gives ${value}, not ${JSON.stringify(l.value)}`;
};

let lines = 0, end: number | undefined, failed = 0;
const counts: Record<string, number> = {}, known: Record<string, number> = {}, refusals: Record<string, number> = {};
let faults: string[] = [], harmless: Record<string, string> = {};
const found = new Map<string, string>();
const fail = (message: string) => { if (failed++ < 12) console.error(message.slice(0, 1500)); };
// (not node:readline, which ends a line at U+2028 too, which a JSON string may hold)
async function* input() {
  let rest = "";
  for await (const chunk of process.stdin.setEncoding("utf8")) {
    const all = (rest + chunk).split("\n");
    rest = all.pop()!;
    yield* all;
  }
  if (rest) yield rest;
}
for await (const s of input()) {
  const l = JSON.parse(s);
  if (l.end !== undefined) { end = l.end; continue; }
  lines++;
  if (l.faults) { faults = l.faults; harmless = l.harmless; continue; }
  if (l.fault) {
    if (!found.has(l.fault) && wrong(l) !== undefined) found.set(l.fault, l.id);
    continue;
  }
  counts[l.expect] = (counts[l.expect] ?? 0) + 1;
  // (gen refuses the file, so what the text is does not matter)
  if (l.expect === "file") refusals[l.why] = (refusals[l.why] ?? 0) + 1;
  else if (l.expect === "refused") continue;
  else if (l.expect === "unrefused") fail(`${l.id}: the printer has no text for this, and gen does not refuse it:\n${l.text}`);
  else if (l.expect === "unexpected") fail(`${l.id}: refused for what it should not be (${l.why ?? "nothing"}):\n${l.text}`);
  else if (l.expect === "known") {
    known[l.why] = (known[l.why] ?? 0) + 1;
    if (wrong(l) === undefined) fail(`${l.id}: listed as written wrongly (${l.why}), and it is not; put the list in TS.lean right:\n${l.text}`);
  } else {
    const why = wrong(l);
    if (why !== undefined) fail(`${l.id}: ${why}\n${l.text}\nthe tree: ${JSON.stringify(l.tree)}`);
  }
}
// (the lines of faults are counted with the one that lists them)
if (end !== lines) fail(`the trees broke off: ${lines} lines, and the last says ${end ?? "nothing"}`);
if (!lines) fail("no trees");
if (part === "faults") {
  const missed = faults.filter((f) => !found.has(f) && !(f in harmless));
  const odd = Object.keys(harmless).filter((f) => found.has(f));
  for (const f of missed) fail(`the fault "${f}" is not found`);
  for (const f of odd) fail(`the fault "${f}" is listed as harmless, and ${found.get(f)} finds it`);
  console.log(`printer ${part}: ${found.size} of ${faults.length} faults found; not found, and harmless: ${Object.keys(harmless).join(", ")}; ${lines - 1} faulty texts`);
} else {
  const each = Object.entries(counts).map(([k, n]) => `${n} ${k}`).join(", ");
  const listed = Object.entries(known).map(([k, n]) => `${k} ${n}`).join(", ");
  const refused = Object.entries(refusals).map(([k, n]) => `${k}: ${n}`).join("; ");
  console.log(`printer ${part}: ${lines} trees: ${each}${listed ? ` (${listed})` : ""}${refused ? ` (file: ${refused})` : ""}; ${failed} failures`);
}
if (failed) process.exit(1);
