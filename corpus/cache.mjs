// The corpus cache (run by corpus/run.mjs; corpus/README.md, "Cache").
//
// A rerun reuses a step's result only when everything that decides it is
// byte-for-byte what it was; anything else reruns. Three kinds of entry, each
// a JSON file named by the SHA-256 of its inputs (content-addressed, so
// parallel runs, shards and machines never conflict: the same key always
// holds the same result):
//   vec/      Lean's results for a task: the vectors file, the source of every
//             repository module it imports (transitively), the toolchain;
//   gen/      dump-ir and `leanto gen` for a task: the leanto executable
//             itself (its bytes: everything compiled in, include_str'd
//             runtimes too), runtime/, the task's module closure, the toolchain;
//   verdict/  one language's verdict: the generated code (every file gen
//             wrote), the job (function, IR signature, Lean's cases), the
//             runner and harnesses, checker configs, the dev image's tool
//             versions.
// Every key also covers this file, run.mjs, the lakefiles and manifests, the
// docker/ directory and the machine architecture. A timeout is never stored
// (it depends on load). If a module's import can't be resolved to a file in
// the repository or the toolchain, its task is not cached at all.
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync, existsSync, readdirSync, renameSync } from "node:fs";
import { execFileSync } from "node:child_process";

const sha = (...parts) => {
  const h = createHash("sha256");
  for (const p of parts) { const b = typeof p === "string" ? Buffer.from(p) : p; h.update(`${b.length}:`); h.update(b); }
  return h.digest("hex");
};

// every file under dir (sorted, relative paths with contents), or "absent"
export function treeHash(dir, skip = () => false) {
  if (!existsSync(dir)) return sha("absent");
  const files = readdirSync(dir, { withFileTypes: true, recursive: true })
    .filter((e) => e.isFile() || e.isSymbolicLink())
    .map((e) => `${e.parentPath}/${e.name}`.slice(dir.length + 1))
    .filter((f) => !skip(f))
    .sort();
  return sha(...files.flatMap((f) => [f, readFileSync(`${dir}/${f}`)]));
}

export class Cache {
  constructor(root, { dir, read = true, write = true } = {}) {
    this.root = root;
    this.dir = dir;
    this.read = read;
    this.write = write;
    this.stats = {};
    const file = (p) => (existsSync(`${root}${p}`) ? readFileSync(`${root}${p}`) : "absent");
    const corpus = `${root}corpus/`;
    // inputs every key shares
    this.common = sha(
      "leanto-corpus-cache-v1", process.arch,
      readFileSync(new URL(import.meta.url)), readFileSync(`${corpus}run.mjs`),
      ...["lean-toolchain", "lakefile.toml", "lake-manifest.json", "dev/lakefile.toml", "dev/lake-manifest.json",
        "dev/lean-toolchain"].flatMap((p) => [p, file(p)]),
      treeHash(`${root}docker`),
    );
    this.fileHashes = new Map();
  }

  // the leanto executable and the runtimes, once per run (after lake build)
  setLeanto(exe) {
    this.leanto = sha(readFileSync(exe), treeHash(`${this.root}runtime`));
  }

  // tool versions in the dev image, once per run: a checker or interpreter
  // that changed invalidates every verdict, pinned image or not
  setTools() {
    const v = (cmd, ...args) => {
      try { return execFileSync(cmd, args, { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] }); }
      catch (e) { return `${cmd}: ${e.message}`; }
    };
    const c = `${this.root}corpus/`;
    this.tools = sha(
      v("lean", "--version"), v("node", "--version"), v("tsc", "--version"), v("ruby", "--version"),
      v("java", "--version"), v("javac", "--version"), v("go", "version"), v("staticcheck", "-version"),
      v("python", "--version"), v("pyright", "--version"), v("cargo", "--version"), v("cargo", "clippy", "--version"),
      v("rustc", "--version"),
      treeHash(`${c}harness`),
      ...["tests/ts/tsconfig.json", "tests/ts/package.json", "tests/py/pyrightconfig.json", "tests/rs/Cargo.lock"]
        .flatMap((p) => [p, readFileSync(`${this.root}${p}`)]),
    );
  }

  hashFile(path) {
    let h = this.fileHashes.get(path);
    if (!h) { h = sha(path.slice(this.root.length), readFileSync(path)); this.fileHashes.set(path, h); }
    return h;
  }

  // the file of a repository module, "toolchain" for Init/Std/Lean/Lake, null if unknown
  moduleFile(mod) {
    const top = mod.split(".")[0];
    if (["Init", "Std", "Lean", "Lake"].includes(top)) return "toolchain";
    const rel = mod.replaceAll(".", "/") + ".lean";
    const base = top === "Corpus" ? `${this.root}corpus/`
      : top === "CorpusHard" ? `${this.root}corpus/hard/` : this.root;
    return existsSync(base + rel) ? base + rel : null;
  }

  // hashes of a Lean file and every repository module it imports (transitively);
  // null if some import is not a file here
  closure(file) {
    const seen = new Set(), out = [];
    const visit = (f) => {
      if (seen.has(f)) return true;
      seen.add(f);
      out.push(this.hashFile(f));
      const src = readFileSync(f, "utf8");
      // a Lean header: `import`s (any `public`/`meta` prefix) before the first other command
      // (a name it can't read, e.g. «quoted», makes the task uncached)
      for (const m of src.matchAll(/^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+(.*)$/gm)) {
        for (const mod of m[1].replace(/--.*/, "").trim().split(/\s+/).filter((t) => t !== "all")) {
          if (!/^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(mod)) return false;
          const g = this.moduleFile(mod);
          if (g === null) return false;
          if (g !== "toolchain" && !visit(g)) return false;
        }
      }
      return true;
    };
    return visit(file) ? out.sort() : null;
  }

  vecKey(vecFile) {
    const c = this.closure(vecFile);
    return c && sha("vec", this.common, ...c);
  }

  genKey(modFile) {
    const c = this.closure(modFile);
    return c && sha("gen", this.common, this.leanto, ...c);
  }

  verdictKey(lang, job, code) {
    return sha("verdict", lang, this.common, this.tools, JSON.stringify(job), code);
  }

  path(kind, key) { return `${this.dir}/${kind}/${key.slice(0, 2)}/${key}.json`; }

  get(kind, key) {
    const s = (this.stats[kind] ??= { hit: 0, miss: 0 });
    if (key && this.read) {
      const p = this.path(kind, key);
      if (existsSync(p)) {
        try { const v = JSON.parse(readFileSync(p, "utf8")); s.hit++; return v; } catch { /* torn or corrupt: rerun */ }
      }
    }
    s.miss++;
    return undefined;
  }

  put(kind, key, value) {
    if (!key || !this.write) return;
    const p = this.path(kind, key);
    mkdirSync(p.slice(0, p.lastIndexOf("/")), { recursive: true });
    const tmp = `${p}.${process.pid}.${Math.random().toString(36).slice(2)}.tmp`;
    writeFileSync(tmp, JSON.stringify(value));
    renameSync(tmp, p);
  }

  summary() {
    return Object.entries(this.stats).map(([k, s]) => `${k} ${s.hit} hit/${s.miss} miss`).join(", ");
  }
}
