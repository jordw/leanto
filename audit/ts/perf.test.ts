// Microbenchmarks (probe/Probe/Perf.lean, merged output): growth exponents
// against docs/costs.md, and memory.   node --expose-gc perf.test.ts [out-merged|out]
const dir = process.argv[2] ?? "out-merged";
const P = await import(`./probe/${dir}/ts/Probe/Perf.ts`);
const rt = await import(`./probe/${dir}/ts/runtime.ts`);
const gc = (globalThis as any).gc as (() => void) | undefined;
function time(f: () => unknown): number { const t0 = performance.now(); f(); return performance.now() - t0; }
function growth(name: string, sizes: number[], run: (n: number) => unknown) {
  run(sizes[0]!); // warm up
  const ts = sizes.map((n) => Math.min(...[0, 1, 2].map(() => time(() => run(n)))));
  const k = Math.log(ts.at(-1)! / ts[0]!) / Math.log(sizes.at(-1)! / sizes[0]!);
  console.log(`${name}: ${sizes.map((n, i) => `n=${n} ${ts[i]!.toFixed(1)}ms`).join(", ")}  → exponent ${k.toFixed(2)}`);
}
const sizes = [4000, 8000, 16000, 32000];
console.log("== a state machine the host drives: s = step(s, e), one call per event");
growth("host loop over step()", sizes, (n) => { let s = { log: [] as bigint[], n: 0n }; for (let i = 0; i < n; i++) s = P.step(s, BigInt(i)); return s; });
growth("steps(s, n) (the loop inside Lean)", sizes, (n) => P.steps({ log: [], n: 0n }, BigInt(n)));
console.log("== a map the host updates while it keeps an old version (a snapshot)");
for (const updates of [1e5, 2e5, 4e5]) {
  gc?.();
  const h0 = process.memoryUsage().heapUsed;
  let m = P.bumps(rt.mapEmpty(), 10n);   // 10 keys
  const snapshot = m;
  for (let i = 0; i < updates; i++) m = P.bump(m, BigInt(i % 10));
  gc?.();
  const h1 = process.memoryUsage().heapUsed;
  const t = time(() => P.count(snapshot, 3n));
  console.log(`  ${updates} updates of a 10-key map, snapshot kept: heap +${((h1 - h0) / 1e6).toFixed(1)} MB; first read of the snapshot ${t.toFixed(1)} ms; map size ${m.size}`);
  void snapshot;
}
console.log("  (Lean: the first update copies the 10-key map once, then updates in place: memory and the snapshot read are O(10))");
console.log("== maps with structure keys (rt.ValueMap) against bigint keys");
for (const n of [100000]) {
  const a = time(() => P.natMap(BigInt(n))), b = time(() => P.ptMap(BigInt(n)));
  console.log(`  ${n} inserts + ${n} lookups: bigint keys ${a.toFixed(0)} ms, {x, y} keys ${b.toFixed(0)} ms (${(b / a).toFixed(1)}x)`);
}
console.log("== string search (rw/rustic-crow strFindStr) on a non-ASCII string: é + a×n, pattern a×(n/4) + b");
growth("findAt (TS)", [20000, 40000, 80000], (n) => P.findAt("é" + "a".repeat(n), "a".repeat(n / 4) + "b"));
console.log("  Lean (expected/PerfLean.jsonl, #eval):", (await import("node:fs")).readFileSync(new URL("./probe/expected/PerfLean.jsonl", import.meta.url), "utf8").trim().split("\n").map((l) => { const c = JSON.parse(l); return `n=${c.args[0]} ${(Number(c.r) / 1000).toFixed(1)}ms`; }).join(", "));
growth("findAt (TS), ASCII string (indexOf)", [20000, 40000, 80000], (n) => P.findAt("e" + "a".repeat(n), "a".repeat(n / 4) + "b"));
