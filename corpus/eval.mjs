// The VERINA corpus through the Core IR evaluator (corpus/README.md, "Through
// the evaluator"). Run inside the dev container from the repository root:
//   bin/dev --dev node corpus/eval.mjs [--set hard] [--only id,id]
// (after `bin/dev --dev lake build leanto-corpus-eval Corpus`).
//
// For each vendored task (manifest status ok or precond-stripped; excluded
// tasks have no Corpus module), it runs `leanto-corpus-eval` in its own process
// (tests/ir/Corpus.lean) on the task's vectors (corpus/vectors/<id>.json), and
// aggregates the per-task lines it prints: the same agree / disagree / failed /
// refused / not run table as tests/ir/Eval.lean's. Every disagreement is
// printed with its repro: the function, its arguments, Lean's JSON result and
// the evaluator's. A disagreement is a lowering-bug candidate. Exit 1 if any
// case disagreed or failed.
import { readFileSync, existsSync } from "node:fs";
import { execFile } from "node:child_process";

const root = new URL("..", import.meta.url).pathname;
const argv = process.argv.slice(2);
const only = argv.includes("--only") ? argv[argv.indexOf("--only") + 1].split(",") : null;
// --set hard: the hard corpus (corpus/hard/); VERINA otherwise
const hard = argv.includes("--set") && argv[argv.indexOf("--set") + 1] === "hard";
const setDir = hard ? "corpus/hard/" : "corpus/";
const manifest = JSON.parse(readFileSync(`${root}${setDir}manifest.json`, "utf8"));
const tasks = manifest.filter((t) =>
  (t.status === "ok" || t.status === "precond-stripped") && (!only || only.includes(t.id)));

const run = (id) => new Promise((resolve) => {
  execFile("lake", ["exe", "leanto-corpus-eval", `/work/${setDir}manifest.json`, `/work/${setDir}vectors`, id],
    { cwd: `${root}dev`, timeout: 600_000, maxBuffer: 1 << 26 }, (err, stdout, stderr) =>
      resolve({ id, code: err ? err.code ?? 1 : 0, stdout, stderr }));
});

const rows = [];
const reasons = new Map();
const repros = [];
for (const t of tasks) {
  const r = await run(t.id);
  if (!existsSync(`${root}${setDir}vectors/${t.id}.json`)) {
    rows.push({ id: t.id, name: t.name, agree: 0, disagree: 0, failed: 0, refused: 0, notRun: 0, status: "no Lean results (corpus/vectors/<id>.json is missing: its vector program did not run)" });
    console.log(`${t.id} ${t.name}: no Lean results`);
    continue;
  }
  const result = r.stdout.split("\n").find((l) => l.startsWith("RESULT "));
  if (!result) {
    const why = (r.stderr.trim().split("\n").pop() || `exit ${r.code}`).slice(0, 300);
    rows.push({ id: t.id, name: t.name, agree: 0, disagree: 0, failed: 0, refused: 0, notRun: 0, status: `error: ${why}` });
    console.log(`${t.id} ${t.name}: error: ${why}`);
    continue;
  }
  const [id, name, agree, dis, fail, ref, notRun, status] = result.slice("RESULT ".length).split("\t");
  rows.push({ id, name, agree: +agree, disagree: +dis, failed: +fail, refused: +ref, notRun: +notRun, status });
  for (const l of r.stdout.split("\n")) {
    if (l.startsWith("REASON ")) {
      const [n, text] = l.slice(7).split("\t");
      reasons.set(text, (reasons.get(text) ?? 0) + +n);
    } else if (l.startsWith("DISAGREE ")) repros.push(l.slice(9));
  }
  console.log(`${id} ${name}: ${agree} agree, ${dis} disagree, ${fail} failed, ${ref} refused, ${notRun} not run`);
}

const sum = (k) => rows.reduce((a, r) => a + r[k], 0);
const tasksNotLowered = rows.filter((r) => r.status !== "lowered");
console.log("");
console.log("| tasks | agree | disagree | failed | refused | not run |");
console.log("|---:|---:|---:|---:|---:|---:|");
console.log(`| ${rows.length} | ${sum("agree")} | ${sum("disagree")} | ${sum("failed")} | ${sum("refused")} | ${sum("notRun")} |`);
if (tasksNotLowered.length) {
  console.log(`\ntasks not run, with the reason (${tasksNotLowered.length}):`);
  for (const r of tasksNotLowered) console.log(`  ${r.id} ${r.name}: ${r.status}`);
}
if (reasons.size) {
  console.log("\nrefused, by reason:");
  for (const [text, n] of [...reasons].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1))) console.log(`  ${n}  ${text}`);
}
if (repros.length) {
  console.log(`\nDISAGREEMENTS (${repros.length}; lowering-bug candidates):`);
  for (const r of repros) console.log(`  ${r}`);
}
// A task that errored or has no Lean results ran no cases at all: counting
// only disagree/failed let such a row (all-zero counts) pass with exit 0.
const badRows = rows.filter((r) => r.status.startsWith("error:") || r.status.startsWith("no Lean results"));
const bad = sum("disagree") + sum("failed") + badRows.length;
if (badRows.length) console.log(`\n${badRows.length} task(s) errored or had no Lean results (counted as bad)`);
process.exit(bad ? 1 : 0);
