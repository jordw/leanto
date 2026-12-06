// The scaling benchmarks (Fixtures/Perf.lean) timed in TypeScript for
// `bin/test --perf`: prints `bench<TAB>n<TAB>seconds per call` for every size
// in tests/perf/benches.tsv, as tests/perf/Perf.lean does for Lean.
// tests/perf/compare.py compares how the times grow. Not a test file
// (`node --test` runs *.test.ts only).
import { readFileSync } from "node:fs";
import { performance } from "node:perf_hooks";
import { run } from "./gen/Fixtures/Cases.ts";
import { stepConsume, type Log } from "./gen/Fixtures/HostStep.ts";

/** Benchmarks host code drives itself: `perf.hostStep`, a state machine fed
one event per call through its consuming entry point (Lean's `perf.hostStep`
is the same loop inside Lean). */
const hostBenches: Record<string, (n: number) => number> = {
  hostStep: (n) => {
    let s: Log = { log: [], count: 0n };
    for (let i = 1; i <= n; i++) s = stepConsume(s, BigInt(i));
    return s.log.length + Number(s.count);
  },
};

/** Seconds per call: calls repeated for at least 20 ms. */
function sample(w: string, n: number): number {
  const host = hostBenches[w];
  const start = performance.now();
  let k = 0;
  let now = start;
  let sink = 0;
  while (k === 0 || now - start < 20) {
    sink += host !== undefined ? host(n) : run(`perf.${w}`, String(n)).length;
    k++;
    now = performance.now();
  }
  if (sink === 0) console.error(`${w}: empty result`);
  return (now - start) / 1000 / k;
}

function median3(w: string, n: number): number {
  const xs = [sample(w, n), sample(w, n), sample(w, n)].sort((a, b) => a - b);
  return xs[1]!;
}

const path = process.argv[2] ?? new URL("../perf/benches.tsv", import.meta.url).pathname;
for (const line of readFileSync(path, "utf8").split("\n")) {
  if (line.startsWith("#") || line.trim() === "") continue;
  const [w = "", sizes = ""] = line.split("\t");
  const ns = sizes.split(" ").map(Number);
  // warm up (the JIT) for 0.3 s at the smallest size
  const t0 = performance.now();
  while (performance.now() - t0 < 300) sample(w, ns[0] ?? 1);
  for (const n of ns) {
    const t = median3(w, n);
    console.log(`${w}\t${n}\t${t}`);
    if (t > 2) break;
  }
}
