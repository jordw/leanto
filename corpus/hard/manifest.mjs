// Writes corpus/hard/manifest.json from corpus/hard/programs.json: one task per
// exported entry of each program (proposals/hard-corpus.md). Run:
//   node corpus/hard/manifest.mjs
// A program is a group of modules (its `modules`); each entry names its own
// module, so refusals are per module: a module the compiler refuses is listed
// in `refused`, has no vector program, and its entries are measured as refused.
// Every refused module also names `refusedReasons`: the substrings of the
// refusal errors leanto must report for it, which bin/corpus checks by
// actually building each refused module (a module that now translates, or
// is refused for a different reason, fails the corpus run).
// Every task names its module, its file and its program's vector program, so
// run.mjs (--set hard) and the evaluator need no other knowledge of the layout.
import { existsSync, readFileSync, writeFileSync } from "node:fs";

const dir = new URL(".", import.meta.url).pathname;
const repo = "corpus/hard/";
const programs = JSON.parse(readFileSync(`${dir}programs.json`, "utf8"));
const tasks = [];
const seen = new Set();
for (const p of programs) {
  for (const m of p.modules) {
    if (!m.startsWith("CorpusHard.")) throw new Error(`${p.program}: module ${m} must be CorpusHard.*`);
  }
  const refused = new Set(p.refused ?? []);
  for (const m of refused) if (!p.modules.includes(m)) throw new Error(`${p.program}: refused ${m} is not a module of it`);
  const refusedReasons = p.refusedReasons ?? {};
  for (const m of Object.keys(refusedReasons)) {
    if (!refused.has(m)) throw new Error(`${p.program}: refusedReasons for ${m}, which is not refused`);
  }
  for (const m of refused) {
    const rs = refusedReasons[m];
    if (!rs?.length || rs.some((r) => typeof r !== "string" || !r)) {
      throw new Error(`${p.program}: refused ${m} needs a non-empty refusedReasons entry`);
    }
  }
  const vectors = `${repo}vectors/${p.program}.lean`;
  const buildable = p.modules.filter((m) => !refused.has(m));
  if (buildable.length && !existsSync(`${dir}vectors/${p.program}.lean`)) {
    throw new Error(`${p.program}: vector program vectors/${p.program}.lean is missing`);
  }
  for (const e of p.entries) {
    if (seen.has(e.name)) throw new Error(`entry ${e.name} is listed twice`);
    seen.add(e.name);
    if (!p.modules.includes(e.module)) throw new Error(`${e.name}: module ${e.module} is not a module of ${p.program}`);
    const leaf = e.module.split(".").at(-1);
    tasks.push({
      id: e.name, name: e.name, status: "ok", module: e.module, leaf, program: p.program,
      domain: p.domain, provenance: p.provenance,
      refused: refused.has(e.module),
      ...(refused.has(e.module) ? { refusedReasons: refusedReasons[e.module] } : {}),
      file: `${repo}${e.module.replaceAll(".", "/")}.lean`,
      vectors: refused.has(e.module) ? null : vectors,
    });
  }
}
writeFileSync(`${dir}manifest.json`, JSON.stringify(tasks, null, 1) + "\n");
const refusedCount = tasks.filter((t) => t.refused).length;
console.log(`wrote corpus/hard/manifest.json: ${tasks.length} tasks (${refusedCount} in refused modules) in ${programs.length} programs`);
