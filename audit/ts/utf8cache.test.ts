// rw/rustic-crow's module-level UTF-8 cache (runtime.ts utf8Of) keeps the
// last strings used for positions, and their UTF-8 copies, after the call.
const P = await import("./probe/out-merged/ts/Probe/Perf.ts");
const gc = (globalThis as any).gc as () => void;
gc(); const h0 = process.memoryUsage();
(() => { for (let i = 0; i < 4; i++) P.findAt("é" + String(i).repeat(20_000_000), "zz"); })();
gc(); const h1 = process.memoryUsage();
console.log(`after 4 searches in 20 MB strings, nothing held by the caller: heap +${((h1.heapUsed - h0.heapUsed) / 1e6).toFixed(0)} MB, external (UTF-8 copies) +${((h1.external + h1.arrayBuffers - h0.external - h0.arrayBuffers) / 1e6).toFixed(0)} MB`);
