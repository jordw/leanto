// Measure leanto on the corpus (run by bin/corpus, inside the dev container).
// For each vendored task (corpus/manifest.json):
//   1. Lean's results on the task's test inputs: run corpus/vectors/<id>.lean,
//      write corpus/vectors/<id>.json;
//   2. `leanto dump-ir Corpus.Verina.<id>`: lowered, or its errors;
//   3. if it lowered and the harnesses can build its argument and result types
//      (from the IR), generate TS, Ruby, Java, Go, Python and Rust, type-check the
//      generated code with the checkers bin/test uses (tsc strict, ruby -wc,
//      javac -Xlint:all -Werror, gofmt/go vet/staticcheck, pyright --strict,
//      cargo clippy -D warnings; a checker failure is a failure, kind "check"), run each language's
//      harness (corpus/harness/) on every case and compare with Lean's result.
// Writes corpus/results.json; corpus/report.mjs turns it into REPORT.md.
//   node corpus/run.mjs [--only id,id] [--jobs N]
import { readFileSync, writeFileSync, mkdirSync, rmSync, existsSync, readdirSync, copyFileSync } from "node:fs";
import { execFile } from "node:child_process";
import { cpus } from "node:os";

const root = new URL("..", import.meta.url).pathname;
const work = `${root}.lake/corpus`;
const argv = process.argv.slice(2);
const opt = (k) => { const i = argv.indexOf(k); return i >= 0 ? argv[i + 1] : undefined; };
const only = opt("--only")?.split(",");
const jobs = Number(opt("--jobs") ?? cpus().length);
const LANGS = ["ts", "rb", "java", "go", "py", "rs"];
const TIMEOUT = 120_000;

function sh(cmd, args, { cwd = root, timeout = TIMEOUT, env } = {}) {
  return new Promise((resolve) => {
    const t0 = Date.now();
    execFile(cmd, args, { cwd, env, timeout, maxBuffer: 1 << 28, killSignal: "SIGKILL" }, (err, stdout, stderr) => {
      resolve({ code: err ? (err.killed ? "timeout" : err.code ?? 1) : 0, stdout, stderr, ms: Date.now() - t0 });
    });
  });
}
// run in the dev package (dev/lakefile.toml), where the Corpus library is built
const devpkg = `${root}dev`;
const leanto = (...a) => sh("lake", ["env", `${root}.lake/build/bin/leanto`, ...a], { cwd: devpkg });

// --- types the harnesses can decode/encode (IR Ty JSON) ---
const k = (t) => (typeof t === "string" ? t : t.k);
function unsupported(t, inOption = false) {
  switch (k(t)) {
    case "nat": case "int": case "bool": case "string": case "char": return null;
    case "uint": return [8, 16, 32, 64].includes(t.bits) ? null : `UInt${t.bits}`;
    case "list": case "array": return unsupported(t.of);
    case "option": return inOption ? "nested Option" : unsupported(t.of, true);
    case "prod": return unsupported(t.fst) ?? unsupported(t.snd);
    case "named": return `user type ${t.name}`;
    default: return k(t);
  }
}

// --- Go: a main package per function ---
function goTy(t) {
  switch (k(t)) {
    case "nat": return "rt.Nat";
    case "int": return "rt.Int";
    case "bool": return "bool";
    case "string": return "string";
    case "char": return "rune";
    case "uint": return `uint${t.bits}`;
    case "list": case "array": return `[]${goTy(t.of)}`;
    case "option": return `rt.Option[${goTy(t.of)}]`;
    case "prod": return `rt.Pair[${goTy(t.fst)}, ${goTy(t.snd)}]`;
  }
  throw new Error(`go type ${JSON.stringify(t)}`);
}
function goDec(t) { // a Go func(any) T
  switch (k(t)) {
    case "nat": return "decNat";
    case "int": return "decInt";
    case "bool": return "decBool";
    case "string": return "decStr";
    case "char": return "decChar";
    case "uint": return `func(j any) uint${t.bits} { return uint${t.bits}(decUint(j, ${t.bits})) }`;
    case "list": case "array": return `func(j any) ${goTy(t)} { return decList(j, ${goDec(t.of)}) }`;
    case "option": return `func(j any) ${goTy(t)} { return decOpt(j, ${goDec(t.of)}) }`;
    case "prod": return `func(j any) ${goTy(t)} { return decPair(j, ${goDec(t.fst)}, ${goDec(t.snd)}) }`;
  }
}
function goEnc(t) { // a Go func(T) any
  switch (k(t)) {
    case "nat": return "encNat";
    case "int": return "encInt";
    case "bool": return "encBool";
    case "string": return "encStr";
    case "char": return "encChar";
    case "uint": return `func(x uint${t.bits}) any { return encUint(uint64(x)) }`;
    case "list": case "array": return `func(x ${goTy(t)}) any { return encList(x, ${goEnc(t.of)}) }`;
    case "option": return `func(x ${goTy(t)}) any { return encOpt(x, ${goEnc(t.of)}) }`;
    case "prod": return `func(x ${goTy(t)}) any { return encPair(x, ${goEnc(t.fst)}, ${goEnc(t.snd)}) }`;
  }
}

// --- Rust: a harness crate per function, depending on the generated crate ---
function rsTy(t) {
  switch (k(t)) {
    case "nat": return "Nat";
    case "int": return "Int";
    case "bool": return "bool";
    case "string": return "String";
    case "char": return "char";
    case "uint": return `u${t.bits}`;
    case "list": case "array": return `List<${rsTy(t.of)}>`;
    case "option": return `Option<${rsTy(t.of)}>`;
    case "prod": return `(${rsTy(t.fst)}, ${rsTy(t.snd)})`;
  }
  throw new Error(`rust type ${JSON.stringify(t)}`);
}
function rsDec(t) { // a Rust Fn(&Value) -> T
  switch (k(t)) {
    case "nat": return "dec_nat";
    case "int": return "dec_int";
    case "bool": return "dec_bool";
    case "string": return "dec_str";
    case "char": return "dec_char";
    case "uint": return `|j: &Value| dec_uint(j) as u${t.bits}`;
    case "list": case "array": return `|j: &Value| dec_list(j, ${rsDec(t.of)})`;
    case "option": return `|j: &Value| dec_opt(j, ${rsDec(t.of)})`;
    case "prod": return `|j: &Value| dec_pair(j, ${rsDec(t.fst)}, ${rsDec(t.snd)})`;
  }
}
function rsEnc(t) { // a Rust Fn(T) -> Value
  switch (k(t)) {
    case "nat": return "enc_nat";
    case "int": return "enc_int";
    case "bool": return "enc_bool";
    case "string": return "enc_str";
    case "char": return "enc_char";
    case "uint": return `|x: u${t.bits}| enc_uint(x as u64)`;
    case "list": case "array": return `|x: ${rsTy(t)}| enc_list(x, ${rsEnc(t.of)})`;
    case "option": return `|x: ${rsTy(t)}| enc_opt(x, ${rsEnc(t.of)})`;
    case "prod": return `|x: ${rsTy(t)}| enc_pair(x, ${rsEnc(t.fst)}, ${rsEnc(t.snd)})`;
  }
}
// one cargo target dir per worker: the dependencies are built once per worker
const rsTargets = Array.from({ length: jobs }, (_, i) => `${root}.lake/corpus-rs-target/${i}`);

// find generated files (paths depend on the backend's naming)
function findFile(dir, pred) {
  if (!existsSync(dir)) return null;
  for (const e of readdirSync(dir, { withFileTypes: true, recursive: true })) {
    if (e.isFile() && pred(e.name, `${e.parentPath}/${e.name}`)) return `${e.parentPath}/${e.name}`;
  }
  return null;
}

const eq = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const clip = (s, n = 1500) => (s.length > n ? s.slice(0, n) + "…" : s);

// The checkers bin/test runs on generated code; null if clean, else the output.
async function check(lang, dir) {
  const fail = (r) => (r.code !== 0 ? clip(`${r.stdout}${r.stderr}`.trim() || `exit ${r.code}`) : null);
  const files = (ext) => readdirSync(dir, { withFileTypes: true, recursive: true })
    .filter((e) => e.isFile() && e.name.endsWith(ext)).map((e) => `${e.parentPath}/${e.name}`).sort();
  if (lang === "ts") {
    copyFileSync(`${root}tests/ts/tsconfig.json`, `${dir}/tsconfig.json`);
    copyFileSync(`${root}tests/ts/package.json`, `${dir}/package.json`);
    return fail(await sh("tsc", ["-p", `${dir}/tsconfig.json`]));
  }
  if (lang === "rb") {
    // `ruby -wc` exits 0 on warnings: any output on stderr fails
    for (const f of files(".rb")) {
      const r = await sh("ruby", ["-wc", f]);
      if (r.code !== 0 || r.stderr.trim()) return clip(r.stderr || `exit ${r.code}`);
    }
    return null;
  }
  if (lang === "java") {
    return fail(await sh("javac", ["--release", "25", "-Xlint:all", "-Werror", "-encoding", "UTF-8",
      "-d", `${dir}/checkout`, ...files(".java")]));
  }
  if (lang === "go") {
    const f = await sh("gofmt", ["-l", "."], { cwd: dir });
    if (f.code !== 0 || f.stdout.trim()) return clip(`not gofmt-clean: ${f.stdout}${f.stderr}`);
    return fail(await sh("go", ["vet", "./..."], { cwd: dir }))
      ?? fail(await sh("staticcheck", ["-checks", "all", "./..."], { cwd: dir }));
  }
  if (lang === "rs") {
    copyFileSync(`${root}tests/rs/Cargo.lock`, `${dir}/Cargo.lock`);
    const target = rsTargets.pop();
    const r = await sh("cargo", ["clippy", "-q", "--offline", "--", "-D", "warnings"],
      { cwd: dir, env: { ...process.env, CARGO_TARGET_DIR: target } });
    rsTargets.push(target);
    return fail(r);
  }
  copyFileSync(`${root}tests/py/pyrightconfig.json`, `${dir}/pyrightconfig.json`);
  return fail(await sh("pyright", ["-p", `${dir}/pyrightconfig.json`]));
}

async function runLang(lang, id, dir, jobFile, job) {
  const g = await leanto("gen", `Corpus.Verina.${id}`, "--to", lang, "--out", dir);
  if (g.code !== 0) return { status: "fail", kind: "gen", detail: clip(g.stderr || g.stdout) };
  const checked = await check(lang, dir);
  const r = await runBehaviour(lang, id, dir, jobFile, job);
  // a behaviour failure comes first; clean behaviour with a checker failure is a "check" failure
  if (checked === null) return r;
  if (r.status === "pass") return { status: "fail", kind: "check", detail: checked, cases: r.cases, ms: r.ms };
  return { ...r, check: checked };
}

async function runBehaviour(lang, id, dir, jobFile, job) {
  const base = id.toLowerCase();
  let r;
  if (lang === "ts") {
    const f = findFile(dir, (n) => n === `${id}.ts`);
    r = await sh("node", [`${root}corpus/harness/ts.mjs`, f, jobFile]);
  } else if (lang === "rb") {
    const f = findFile(dir, (n, p) => n === `${base}.rb` && p.includes("/corpus/"));
    r = await sh("ruby", [`${root}corpus/harness/rb.rb`, f, jobFile]);
  } else if (lang === "java") {
    const f = findFile(dir, (n, p) => n.toLowerCase() === `${base}.java` && p.includes("/corpus/"));
    const srcs = [];
    for (const e of readdirSync(dir, { withFileTypes: true, recursive: true }))
      if (e.isFile() && e.name.endsWith(".java")) srcs.push(`${e.parentPath}/${e.name}`);
    const c = await sh("javac", ["--release", "25", "-encoding", "UTF-8", "-nowarn", "-d", `${dir}/out`,
      ...srcs, `${root}corpus/harness/Harness.java`]);
    if (c.code !== 0) return { status: "fail", kind: "build", detail: clip(c.stderr || c.stdout) };
    r = await sh("java", ["-cp", `${dir}/out`, "Harness", f, jobFile]);
  } else if (lang === "rs") {
    const f = findFile(dir, (n, p) => n === `${base}.rs` && p.includes("/src/corpus/"));
    if (!f) return { status: "fail", kind: "harness", detail: `no generated module for ${id}` };
    const src = readFileSync(f, "utf8");
    const esc = job.fn.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    const fnName = src.match(new RegExp("^/// Lean: `" + esc + "`[^\\n]*\\npub fn (\\w+)", "m"))?.[1];
    if (!fnName) return { status: "fail", kind: "harness", detail: `no generated function for ${job.fn}` };
    const crate = readFileSync(`${dir}/Cargo.toml`, "utf8").match(/^name = "([^"]+)"/m)[1];
    const modPath = f.slice(`${dir}/src/`.length, -".rs".length).replaceAll("/", "::");
    const h = `${dir}-harness`;
    mkdirSync(`${h}/src`, { recursive: true });
    writeFileSync(`${h}/Cargo.toml`, `[package]
name = "corpus-harness"
version = "0.1.0"
edition = "2024"
publish = false

[dependencies]
# the harness converts values through Nat and Int, which a crate whose
# code never uses them leaves out by default
gen_crate = { package = "${crate}", path = "${dir}", features = ["bigint"] }
serde_json = "1"
`);
    copyFileSync(`${root}tests/rs/Cargo.lock`, `${h}/Cargo.lock`);
    copyFileSync(`${root}corpus/harness/harness.rs.txt`, `${h}/src/harness.rs`);
    // decoded into locals, passed with `Arg::get` (by value, or as `&str`
    // where the function only reads a string)
    const lets = job.params.map((t, i) => `    let a${i} = (${rsDec(t)})(&args[${i}]);\n`).join("");
    const args = job.params.map((_, i) => `Arg::get(&a${i})`).join(", ");
    writeFileSync(`${h}/src/main.rs`, `#![allow(unused_imports, clippy::all)]
mod harness;
use gen_crate::rt::{Int, List, Nat};
use harness::*;
use serde_json::Value;

fn call(args: &[Value]) -> Value {
${lets}    (${rsEnc(job.ret)})(gen_crate::${modPath}::${fnName}(${args}))
}

fn main() {
    run(call);
}
`);
    const target = rsTargets.pop();
    const b = await sh("cargo", ["build", "-q", "--offline", "--release"], { cwd: h, env: { ...process.env, CARGO_TARGET_DIR: target } });
    rsTargets.push(target);
    if (b.code !== 0) return { status: "fail", kind: "build", detail: clip(b.stderr || b.stdout) };
    copyFileSync(`${target}/release/corpus-harness`, `${h}/corpus.bin`);
    r = await sh(`${h}/corpus.bin`, [jobFile]);
  } else if (lang === "py") {
    const f = findFile(dir, (n, p) => n === `${base}.py` && p.includes("/corpus/"));
    // warnings as errors, as bin/test imports every generated module
    r = await sh("python", ["-W", "error", `${root}corpus/harness/py.py`, f, jobFile]);
  } else {
    const f = findFile(dir, (n, p) => n === `${base}.go` && p.includes("/corpus/"));
    const src = readFileSync(f, "utf8");
    const pkg = src.match(/^package (\w+)/m)[1];
    const fnName = src.match(new RegExp("^// (\\w+) is Lean's `" + job.fn.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + "`", "m"))?.[1];
    if (!fnName) return { status: "fail", kind: "harness", detail: `no generated function for ${job.fn}` };
    const imp = `leanto.gen/${f.slice(dir.length + 1, f.lastIndexOf("/"))}`;
    mkdirSync(`${dir}/corpusmain`, { recursive: true });
    copyFileSync(`${root}corpus/harness/harness.go.txt`, `${dir}/corpusmain/harness.go`);
    const args = job.params.map((t, i) => `(${goDec(t)})(args[${i}])`).join(", ");
    writeFileSync(`${dir}/corpusmain/main.go`, `package main

import (
	"leanto.gen/rt"
	fn "${imp}"
)

var _ rt.Nat

func call(args []any) any {
	return (${goEnc(job.ret)})(fn.${fnName}(${args}))
}
`);
    void pkg;
    const b = await sh("go", ["build", "-o", `${dir}/corpus.bin`, "./corpusmain"], { cwd: dir });
    if (b.code !== 0) return { status: "fail", kind: "build", detail: clip(b.stderr || b.stdout) };
    r = await sh(`${dir}/corpus.bin`, [jobFile]);
  }
  if (r.code === "timeout") return { status: "fail", kind: "timeout", detail: `no result within ${TIMEOUT / 1000} s` };
  let out;
  try { out = JSON.parse(r.stdout.trim().split("\n").pop()); } catch {
    // the generated code itself failed to load (the error is in a generated file)
    const kind = (r.stderr || "").includes(`${dir}/`) ? "load" : "harness";
    return { status: "fail", kind, detail: clip(`exit ${r.code}: ${r.stderr || r.stdout}`) };
  }
  if (out.fatal) return { status: "fail", kind: "harness", detail: out.fatal };
  const bad = [];
  job.cases.forEach((c, i) => {
    const o = out[i];
    if (o && "got" in o && eq(o.got, c.result)) return;
    bad.push({ case: i, args: c.args, lean: c.result, ...(o && "got" in o ? { host: o.got } : { error: o?.error ?? "no output" }) });
  });
  const ms = r.ms;
  if (!bad.length) return { status: "pass", cases: job.cases.length, ms };
  const kind = bad.some((b) => "host" in b) ? "mismatch" : "crash";
  return { status: "fail", kind, cases: job.cases.length, failed: bad.length, bad: bad.slice(0, 5), ms };
}

async function measure(entry) {
  const { id, name } = entry;
  const dir = `${work}/${id}`;
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  const t0 = Date.now();
  const res = { id, name, upstream: entry.status, tests: entry.tests };
  // 1. Lean's results
  const v = await sh("lake", ["env", "lean", "--run", `${root}corpus/vectors/${id}.lean`], { cwd: devpkg });
  let cases = null;
  if (v.code === 0) {
    cases = JSON.parse(v.stdout);
    writeFileSync(`${root}corpus/vectors/${id}.json`, JSON.stringify(cases) + "\n");
  } else {
    res.vectorsError = clip(v.stderr || v.stdout, 800);
  }
  // 2. lowering
  const ir = await leanto("dump-ir", `Corpus.Verina.${id}`);
  res.lowered = ir.code === 0;
  if (!res.lowered) {
    res.errors = parseErrors(ir.stderr);
    if (!res.errors.length) res.errors = [{ msg: clip(ir.stderr || ir.stdout || `exit ${ir.code}`, 800) }];
  }
  // 3. behaviour
  const skip = (reason) => { res.langs = Object.fromEntries(LANGS.map((l) => [l, { status: "skip", reason }])); };
  if (!res.lowered) skip("not lowered");
  else if (!cases) skip("no Lean results (vectors did not run)");
  else {
    const mods = JSON.parse(ir.stdout);
    const fn = mods.flatMap((m) => m.fns).find((f) => f.exported && f.name === name);
    const why = !fn ? `no exported function ${name} in IR`
      : fn.typeParams.length ? "generic function"
      : [...fn.params.map((p) => p.ty), fn.ret].map((t) => unsupported(t)).find((x) => x);
    if (fn) res.sig = { params: fn.params.map((p) => p.ty), ret: fn.ret };
    if (why) skip(`harness: ${why}`);
    else {
      const job = { fn: name, params: res.sig.params, ret: res.sig.ret, cases };
      const jobFile = `${dir}/job.json`;
      writeFileSync(jobFile, JSON.stringify(job));
      res.langs = {};
      for (const l of LANGS) res.langs[l] = await runLang(l, id, `${dir}/${l}`, jobFile, job);
    }
  }
  res.ms = Date.now() - t0;
  const summary = LANGS.map((l) => `${l}:${res.langs[l].status}${res.langs[l].kind ? `(${res.langs[l].kind})` : ""}`).join(" ");
  console.log(`${id} ${res.lowered ? "lowered" : "NOT lowered"} ${summary} ${(res.ms / 1000).toFixed(1)}s`);
  return res;
}

// `file:line:col: error: msg\n  in `X`, needed by `Y` ← `Z``
function parseErrors(stderr) {
  const out = [];
  for (const block of stderr.split(/\n(?=\S+:\d+:\d+: error)/)) {
    const m = block.match(/^(\S+):(\d+):(\d+): error: ([\s\S]*?)(?:\n {2}in `([^`]*)`(?:, needed by (.*))?)?\s*$/);
    if (!m) continue;
    out.push({ loc: `${m[1]}:${m[2]}:${m[3]}`, msg: m[4].trim(), in: m[5], via: m[6]?.replaceAll("`", "").split(" ← ") });
  }
  return out;
}

const manifest = JSON.parse(readFileSync(`${root}corpus/manifest.json`, "utf8"));
const todo = manifest.filter((e) => e.status !== "excluded" && (!only || only.includes(e.id)));
const t0 = Date.now();
mkdirSync(work, { recursive: true });
const results = [];
let next = 0;
await Promise.all(Array.from({ length: jobs }, async () => {
  while (next < todo.length) results.push(await measure(todo[next++]));
}));
const order = (a, b) => a.id.localeCompare(b.id, "en", { numeric: true });
results.sort(order);
let all = results;
let seconds = Math.round((Date.now() - t0) / 1000);
if (only && existsSync(`${root}corpus/results.json`)) {
  // merge into the previous full run (whose duration is kept)
  const prev = JSON.parse(readFileSync(`${root}corpus/results.json`, "utf8"));
  all = [...prev.functions.filter((r) => !only.includes(r.id)), ...results].sort(order);
  seconds = prev.seconds;
}
const excluded = manifest.filter((e) => e.status === "excluded").map(({ id, name, error }) => ({ id, name, error }));
writeFileSync(`${root}corpus/results.json`, JSON.stringify({
  corpus: "VERINA (sunblaze-ucb/verina@66b3ce5)", leanto: process.env.LEANTO_COMMIT ?? null,
  seconds, jobs, excluded, functions: all,
}, null, 1) + "\n");
console.log(`measured ${results.length} functions in ${Math.round((Date.now() - t0) / 1000)} s`);
