// The UTF-8 copies the runtime keeps of the strings whose positions it reads
// (`utf8Of`) must not outlive the host's call (TS audit #13): the cache of
// the last 4 strings was module-level, so after four searches in 20 MB
// strings ~200 MB stayed held with nothing held by the caller. It is now
// emptied once the host's synchronous code is done (a microtask). Expected
// positions are Lean's (tests/vectors: `perf.posFindStr`, `pos.find`); here
// only the memory is measured, with loose bounds.
import { test } from "node:test";
import assert from "node:assert/strict";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";
import * as rt from "./gen/runtime.ts";

setFlagsFromString("--expose-gc");
const gc = runInNewContext("gc") as () => void;

const held = () => {
  const m = process.memoryUsage();
  return m.heapUsed + m.external + m.arrayBuffers;
};

test("searching large strings keeps nothing after the call", async () => {
  gc();
  const h0 = held();
  const found = (() => {
    const r: (bigint | null)[] = [];
    for (let i = 0; i < 4; i++) r.push(rt.strFindStr("é" + String(i).repeat(5_000_000), "zz", 0n));
    return r;
  })();
  assert.deepEqual(found, [null, null, null, null]);
  // the cache empties once this synchronous code is done; the UTF-8
  // copies' memory is returned by a sweep that runs after the collection
  for (let i = 0; i < 3; i++) {
    await new Promise((resolve) => setTimeout(resolve, 10));
    gc();
  }
  const grew = held() - h0;
  // was +40 MB (four 5 MB strings and their UTF-8 copies)
  assert.ok(grew < 8e6, `${(grew / 1e6).toFixed(1)} MB still held after the call`);
});

test("the cache still serves a walk over one string within a call", () => {
  // 20,000 position reads on a 20,000-character string: one UTF-8 copy, not
  // one per read (that would take seconds)
  const s = "é" + "a".repeat(20_000);
  const t = performance.now();
  let n = 0n;
  for (let p = 2n; p < 20_002n; p++) n += rt.strGet(s, p) === "a" ? 1n : 0n;
  assert.equal(n, 20_000n);
  assert.ok(performance.now() - t < 1000);
});
