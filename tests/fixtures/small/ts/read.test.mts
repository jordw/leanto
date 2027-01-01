// leanto's reader of TypeScript (Leanto/Backend/TypeScript/TSSyntax.lean) against TypeScript's own parser.
//   node read.test.mts <typescript package> <lines of ReadTS.lean> [<how many must have been read>]
import { createRequire } from "node:module";
import { readFileSync } from "node:fs";
import { converter } from "./tree.mts";
const ts = createRequire(import.meta.url)(process.argv[2]!);
const { block } = converter(ts);

let read = 0, wrong = 0; const unread: string[] = [];
for (const l of readFileSync(process.argv[3]!, "utf8").split("\n")) {
  if (l === "") continue;
  const { text, tree, read: ok } = JSON.parse(l);
  if (!ok) { unread.push(text); continue; }
  const file = ts.createSourceFile("f.ts", text, ts.ScriptTarget.ESNext, true);
  const f = file.statements[0];
  const theirs = [f.name.text, f.parameters.map((p: any) => p.name.text), block(f.body)];
  read++;
  if (file.parseDiagnostics.length || file.statements.length !== 1 || JSON.stringify(theirs) !== JSON.stringify(tree)) {
    if (wrong++ < 3) console.error(`TypeScript reads this otherwise (${file.parseDiagnostics.map((d: any) => d.messageText).join("; ")}):\n${text}\nleanto: ${JSON.stringify(tree)}\ntheirs: ${JSON.stringify(theirs)}\n`);
  }
}
const names = unread.map((t) => /function (\w+)/.exec(t)?.[1]);
console.log(`read.test: ${read} functions read as TypeScript reads them, but for ${wrong}; ${unread.length} not read${process.env.SHOW ? `: ${names.join(" ")}\n${unread.slice(0, 3).join("\n")}` : ""}`);
if (wrong || read < Number(process.argv[4] ?? 1)) process.exit(1);
