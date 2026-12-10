// corpus/results.json -> corpus/REPORT.md (run by bin/corpus).
// Error classes: each lowering error is put in one class by the rules below
// (first match wins), from its message, the library function it is in, and,
// for one message that does not name its cause, the task's source. A function
// counts once per class that blocks it; "only blocker" counts functions whose
// every error is in that class. Note: lowering stops at the first error in
// each declaration, so fixing a class can expose errors behind it.
import { readFileSync, writeFileSync } from "node:fs";
import { execFileSync } from "node:child_process";

const root = new URL("..", import.meta.url).pathname;
// --set hard: the hard corpus (corpus/hard/, its own results, rootcauses and REPORT)
const hard = process.argv.includes("--set") && process.argv[process.argv.indexOf("--set") + 1] === "hard";
const setDir = hard ? `${root}corpus/hard/` : `${root}corpus/`;
const R = JSON.parse(readFileSync(`${setDir}results.json`, "utf8"));
const LANGS = ["ts", "rb", "java", "go", "py", "rs"];
const LANG_NAME = { ts: "TypeScript", rb: "Ruby", java: "Java", go: "Go", py: "Python", rs: "Rust" };
// a task's module file: the hard set's results name it; VERINA's are Corpus/Verina/<id>.lean
const fileOf = new Map(R.functions.map((f) => [f.id, f.file]));
const src = (id) => readFileSync(fileOf.get(id) ? `${root}${fileOf.get(id)}` : `${root}corpus/Corpus/Verina/${id}.lean`, "utf8");

const externName = (e) => e.msg.match(/^`([^`]+)` is implemented natively/)?.[1];
const RULES = [
  ["String/Char functions (`String.mk`, `String.push`, `Char.ofNat`, `String.toList`, positions)",
    (e) => /^(String|Char|Substring)\./.test(externName(e) ?? "") || /String\.toListImpl/.test(e.in ?? "")
      || /^(String|Char)\./.test(e.in ?? "")],
  ["`panic!` and `!` accessors (`get!`, `head!`, `xs[i]!`: `panicCore` has no primitive)",
    (e) => externName(e) === "panicCore"],
  ["order-dependent `Std.HashMap`/`HashSet` operations (`toList`, folds: Lean's hash table order is not reproduced), or unmapped ones",
    (e, id) => /Std\.HashMap|DHashMap|HashSet/.test(e.msg)
      || (/types as values \(`Prop`\)/.test(e.msg) && /HashSet|HashMap/.test(src(id)))],
  ["library code with universe-polymorphic type arguments (`Array.mapIdx`, `Array.foldr`: types as values `Type u`)",
    (e) => /types as values \(`Type u`\)/.test(e.msg)],
  ["`Nat.pow` (`^`) has no primitive", (e) => externName(e) === "Nat.pow"],
  ["bitwise `Nat` ops (`Nat.land`, …) have no primitive", (e) => /^Nat\.(land|lor|xor)$/.test(externName(e) ?? "")],
  ["`Float`", (e) => /`Float` is not supported/.test(e.msg)],
  ["structure with instance parameters (`structure Map (K V) [BEq K]`: dependent type)",
    (e) => /type depends on a value/.test(e.msg)],
  ["other `@[extern]` without primitive", (e) => !!externName(e)],
  ["other", () => true],
];
const classOf = (e, id) => RULES.find(([, f]) => f(e, id))[0];

const fns = R.functions;
const vendored = fns.length;
const upstreamTotal = vendored + R.excluded.length;
const lowered = fns.filter((f) => f.lowered);
const pct = (a, b) => (b ? `${((100 * a) / b).toFixed(1)}%` : "n/a");

// --- histogram ---
const byClass = new Map();
for (const f of fns.filter((f) => !f.lowered)) {
  const cs = [...new Set(f.errors.map((e) => classOf(e, f.id)))];
  for (const c of cs) {
    const s = byClass.get(c) ?? { fns: [], only: 0 };
    s.fns.push(f.id);
    if (cs.length === 1) s.only++;
    byClass.set(c, s);
  }
}
const hist = [...byClass.entries()].sort((a, b) => b[1].fns.length - a[1].fns.length || b[1].only - a[1].only);

// --- unmapped library functions: the leaf (`@[extern]`/no mapping) and the
// library function the user code called (last library name in the chain) ---
const count = (m, k, id) => { const s = m.get(k) ?? new Set(); s.add(id); m.set(k, s); };
const leaf = new Map(), entry = new Map();
for (const f of fns.filter((f) => !f.lowered)) {
  for (const e of f.errors) {
    const ext = externName(e) ?? e.msg.match(/^`([^`]+)` has no native mapping/)?.[1];
    if (ext) count(leaf, ext.replace(/\._at_\..*$/, " (specialised)"), f.id);
    // the chain runs from the failing declaration to the user's; the library
    // function the user code called is the one just before the first user name
    // (specialisations `List.foldl._at_.f.spec_2` count as `List.foldl`)
    const chain = [e.in, ...(e.via ?? [])].filter(Boolean).map((n) => n.replace(/^_private\.Init\.[\w.]*?\.0\./, "").replace(/\._at_\..*$/, ""));
    const isLib = (n) => /^(List|Array|String|Char|Nat|Int|Option|Std|Substring|Id|Init|panic|panicWithPos|panicWithPosWithDecl|inst[A-Z]|Decidable)\b/.test(n);
    const u = chain.findIndex((n) => !isLib(n));
    let lib = u > 0 ? chain[u - 1] : u === 0 ? ext : chain.at(-1) ?? null;
    if (lib && /^panic/.test(lib)) lib = "panic! / xs[i]! (inlined panic)";
    if (lib) count(entry, lib.replace(/\._at_\..*$/, ""), f.id);
  }
}
const top = (m) => [...m.entries()].map(([k, s]) => [k, s.size]).sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));

// --- behaviour ---
// A harness-caused failure (the measurement harness, not the generated
// code) is kind `harness`: reported separately and never scored as a
// product failure. Legacy results recorded the Ruby harness's wrong-module
// calls as per-case `crash` errors from its own public_send; recognize
// that shape (undefined method on a module, harness frame first) too.
const harnessFail = (r) =>
  r.status === "fail" && (r.kind === "harness" ||
    (r.bad?.length > 0 && r.bad.every((b) => /undefined method '[^']+' for module [\w:]+ \| .*corpus\/harness\/rb\.rb/.test(b.error ?? ""))));
const effKind = (r) => (harnessFail(r) ? "harness" : r.kind);
const firstLine = (r) => {
  const s = r.detail ? String(r.detail) : r.bad?.length
    ? ("host" in r.bad[0] ? `host ${JSON.stringify(r.bad[0].host)}` : String(r.bad[0].error ?? "")) : "";
  return s.split("\n").find((x) => x.trim())?.trim() ?? "";
};
const tally = (l) => {
  const t = { pass: 0, fail: 0, skip: 0, harness: 0, kinds: {} };
  for (const f of fns) {
    const r = f.langs[l];
    if (harnessFail(r)) { t.harness++; continue; }
    t[r.status]++;
    if (r.status === "fail") t.kinds[r.kind] = (t.kinds[r.kind] ?? 0) + 1;
  }
  return t;
};
const T = Object.fromEntries(LANGS.map((l) => [l, tally(l)]));
const ran = fns.filter((f) => f.lowered && LANGS.some((l) => f.langs[l].status !== "skip"));
const skips = new Map();
for (const f of fns.filter((f) => f.lowered && f.langs.ts.status === "skip")) count(skips, f.langs.ts.reason, f.id);

const j = (x) => "`" + JSON.stringify(x) + "`";
const L = [];
L.push(hard ? `# leanto on the hard corpus: larger programs, what translates and runs` : `# leanto on VERINA: what translates and runs`, "");
L.push(`Generated by \`bin/corpus${hard ? " --set hard" : ""}\` (corpus/report.mjs${hard ? " --set hard" : ""}) from ${hard ? "corpus/hard" : "corpus"}/results.json; do not edit.`);
// the commit: the results' own (bin/corpus sets LEANTO_COMMIT), else this
// checkout's HEAD (the hard results were written by a direct run.mjs call)
const gitCommit = () => { try { return execFileSync("git", ["rev-parse", "--short", "HEAD"], { cwd: root, encoding: "utf8" }).trim(); } catch { return "?"; } };
L.push(`Corpus: ${R.corpus}; leanto commit ${R.leanto ?? gitCommit()}; run took ${R.seconds} s.`, "");
L.push(`## Totals`, "");
const NAME = hard ? "authored" : "vendored";
L.push(`| | functions | of ${NAME} (${vendored}) | of upstream (${upstreamTotal}) |`, `|---|---|---|---|`);
L.push(`| ${NAME} (build on Lean v4.36.0, core/Std) | ${vendored} | | ${pct(vendored, upstreamTotal)} |`);
L.push(`| **lowered** by leanto (\`dump-ir\` succeeds) | ${lowered.length} | **${pct(lowered.length, vendored)}** | ${pct(lowered.length, upstreamTotal)} |`);
L.push(`| lowered and the harness can build their types | ${ran.length} | ${pct(ran.length, vendored)} | |`);
for (const l of LANGS)
  L.push(`| **${LANG_NAME[l]}: behaviour-correct** (all Lean results reproduced) | ${T[l].pass} | **${pct(T[l].pass, vendored)}** (${pct(T[l].pass, ran.length)} of those run) | ${pct(T[l].pass, upstreamTotal)} |`);
L.push("");
L.push(`Per language (pass / fail / skip, failures by kind; \`check\`: Lean's results reproduced, but the generated code fails the checker bin/test runs: tsc strict, ruby -wc, javac -Xlint:all -Werror, gofmt/go vet/staticcheck, pyright --strict):`, "");
for (const l of LANGS) {
  const k = Object.entries(T[l].kinds).map(([a, b]) => `${a} ${b}`).join(", ");
  L.push(`- ${LANG_NAME[l]}: ${T[l].pass} / ${T[l].fail} / ${T[l].skip}${k ? ` (${k})` : ""}${T[l].harness ? `; harness failures (not scored): ${T[l].harness}` : ""}`);
}
const cases = fns.reduce((a, f) => a + (f.langs.ts.cases ?? 0), 0);
L.push("", hard ? `Test inputs per task are chosen by the author (corpus/hard/vectors/*.lean; ${cases} cases over the tasks run in TS); the expected outputs are Lean's own (corpus/hard/vectors/*.json).`
  : `Test inputs per function come from VERINA's test.json (${cases} cases over the functions run in TS); the expected outputs are Lean's own (corpus/vectors/*.json), not VERINA's.`);
if (skips.size) {
  L.push("", "Lowered but not run (harness cannot build the type; counted, not guessed):", "");
  for (const [k, n] of top(skips)) L.push(`- ${k}: ${n} (${[...skips.get(k)].join(", ")})`);
}
const vecErr = fns.filter((f) => f.vectorsError);
if (vecErr.length) {
  L.push("", hard
    ? "Lean vectors did not run (a type with no JSON encoding (a function, a user structure), or a vector program that does not elaborate):"
    : "Lean vectors did not run (a type with no JSON encoding (a function, a user structure), or a VERINA test input that does not elaborate, e.g. `2.0` for a `Nat`):", "");
  for (const f of vecErr) L.push(`- ${f.id} (\`${f.name}\`): ${(f.vectorsError.split("\n").find((x) => /error/.test(x)) ?? f.vectorsError.split("\n").find((x) => x.trim()) ?? "").trim()}`);
}

L.push("", "## Behaviour mismatches (correctness bugs)", "");
const allBad = fns.flatMap((f) => LANGS.filter((l) => f.langs[l].status === "fail").map((l) => [f, l, f.langs[l]]));
const bad = allBad.filter(([, , r]) => !harnessFail(r));
const harnessBad = allBad.filter(([, , r]) => harnessFail(r));
if (!bad.length) L.push("None: every function that lowered and ran reproduces Lean's result on every input, in every language.");
else {
  // root causes: hand-written in corpus/rootcauses.json after reading the generated code
  const RC = JSON.parse(readFileSync(`${setDir}rootcauses.json`, "utf8"));
  const causeOf = (id, l) => Object.keys(RC).filter((c) => c !== "_comment" && RC[c].tasks[id]?.includes(l));
  L.push(`${new Set(bad.map(([f]) => f.id)).size} functions fail in at least one language (${bad.length} function × language failures). Root causes (from reading the generated code; ${setDir.slice(root.length)}rootcauses.json):`, "");
  if (harnessBad.length) L.push(`${harnessBad.length} further function × language failures are harness-caused (kind \`harness\`, listed under "Every failure" below) and are not counted here or in the totals above.`, "");
  L.push("| root cause | failures | silent wrong result in | functions |", "|---|---|---|---|");
  const rows = Object.keys(RC).filter((c) => c !== "_comment").map((c) => {
    const xs = bad.filter(([f, l]) => causeOf(f.id, l).includes(c));
    const silent = [...new Set(xs.filter(([, , r]) => r.kind === "mismatch" && r.bad.some((b) => "host" in b)).map(([, l]) => LANG_NAME[l]))];
    return [c, xs, silent];
  }).filter(([, xs]) => xs.length).sort((a, b) => b[1].length - a[1].length);
  for (const [c, xs, silent] of rows)
    L.push(`| ${RC[c].title} | ${xs.length} | ${silent.join(", ") || "-"} | ${[...new Set(xs.map(([f]) => f.id))].join(", ")} |`);
  const un = bad.filter(([f, l]) => !causeOf(f.id, l).length);
  if (un.length) L.push(`| **not yet analysed** | ${un.length} | | ${un.map(([f, l]) => `${f.id} (${l})`).join(", ")} |`);
  L.push("");
  for (const [c] of rows) L.push(`- **${RC[c].title}.** ${RC[c].explanation}`);
  L.push("", "Every failure, with inputs (first 5 failing cases per function):", "");
}
for (const kind of ["mismatch", "crash", "timeout", "load", "build", "check", "gen", "harness"]) {
  const xs = allBad.filter(([, , r]) => effKind(r) === kind);
  if (!xs.length) continue;
  L.push(`### ${kind} (${xs.length})`, "");
  for (const [f, l, r] of xs) {
    L.push(`- **${f.id}** \`${f.name}\` in ${LANG_NAME[l]}: ${kind}${r.failed ? `, ${r.failed} of ${r.cases} cases` : ""} — ${firstLine(r)}`);
    if (r.bad) for (const b of r.bad) {
      L.push(`  - input ${j(b.args)}: Lean ${j(b.lean)}, ${LANG_NAME[l]} ${"host" in b ? j(b.host) : `raised \`${String(b.error).slice(0, 300)}\``}`);
    } else L.push("  ```", ...String(r.detail).split("\n").slice(0, 12).map((x) => "  " + x), "  ```");
    if (r.check) L.push("  - the checker also fails:", "  ```", ...String(r.check).split("\n").slice(0, 8).map((x) => "  " + x), "  ```");
  }
  L.push("");
}

L.push("", `## Why functions do not lower (${vendored - lowered.length} of ${vendored})`, "");
L.push("Ranked by the number of functions each class blocks (a function with errors in two classes counts in both; \"only blocker\": all of that function's errors are in this class).", "");
L.push("| class | functions blocked | only blocker | tasks |", "|---|---|---|---|");
for (const [c, s] of hist) L.push(`| ${c} | ${s.fns.length} | ${s.only} | ${s.fns.join(", ")} |`);
L.push("", "### Unmapped library functions", "");
L.push("Library functions the corpus code calls directly that do not lower (the name before the user declaration in the error's `needed by` chain), by functions blocked:", "");
L.push("| library function | functions |", "|---|---|");
for (const [k, n] of top(entry)) L.push(`| \`${k}\` | ${n} |`);
L.push("", "Leaves: `@[extern]` functions without a primitive, and `Std.HashMap` operations without a mapping:", "");
L.push("| function | functions |", "|---|---|");
for (const [k, n] of top(leaf)) L.push(`| \`${k}\` | ${n} |`);

L.push("", "### Every lowering error", "");
for (const f of fns.filter((f) => !f.lowered)) {
  L.push(`- **${f.id}** \`${f.name}\``);
  for (const e of f.errors) L.push(`  - ${e.msg.split("\n")[0]}${e.in ? ` (in \`${e.in}\`${e.via ? `, needed by ${e.via.map((v) => `\`${v}\``).join(" ← ")}` : ""})` : ""}`);
}

L.push("", `## Excluded from the corpus (${R.excluded.length} of ${upstreamTotal}: do not build on Lean v4.36.0 core/Std)`, "");
for (const e of R.excluded) L.push(`- ${e.id} (\`${e.name}\`): ${e.error.split("\n")[0].replace(/^\S+: /, "")}`);
writeFileSync(`${setDir}REPORT.md`, L.join("\n") + "\n");
console.log(`wrote ${setDir.slice(root.length)}REPORT.md: lowered ${lowered.length}/${vendored}; ` +
  LANGS.map((l) => `${l} ${T[l].pass}`).join(", "));
