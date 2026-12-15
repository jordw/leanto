// Updates in a loop (Fixtures/Updates.lean) must not copy what they update.
// `acc ++ [x]` in a fold went through Lean's own `List.appendTR` (2,000
// appends took 8 seconds), then through an array copy per append; a map
// insert copied the map (16,000 took 13 seconds). Now the fold's array is
// updated in place (Leanto/InPlace.lean) and maps keep versions (PMap in the
// runtime): 50,000 steps take milliseconds. A list built by `::` copied the
// array on every cons (16,000 took 0.3 s); it is now built reversed in an
// array of its own. The bounds are loose for slow CI machines. The results
// are Lean's, replayed in every language (Fixtures/Replay/Updates.lean).
import { test } from "node:test";
import assert from "node:assert/strict";
import { appendAll, consAll, consFold, doubleAll, insertAll } from "./gen/Fixtures/Updates.ts";
import * as rt from "./gen/runtime.ts";

function timed(name: string, f: () => bigint): void {
  const t = performance.now();
  f();
  const took = performance.now() - t;
  assert.ok(took < 3000, `${name} took ${took.toFixed(0)} ms`);
}

test("appending one element at a time is linear", () => {
  timed("appendAll(50000)", () => appendAll(50000n));
});

test("inserting one key at a time is linear", () => {
  timed("insertAll(50000)", () => insertAll(50000n));
});

test("building a list with :: is linear", () => {
  timed("consAll(50000)", () => consAll(50000n));
  timed("consFold(50000)", () => consFold(50000n));
  // `double` is not tail recursive: leanto emits it as recursion, one frame
  // per element, so 50,000 is past the JavaScript stack and raises leanto's
  // error naming the entry point (docs/limitations.md, "Recursion depth")
  timed("doubleAll(5000)", () => doubleAll(5000n));
  assert.throws(() => doubleAll(50000n), (e) => e instanceof rt.RecursionTooDeepError && e.fn === "doubleAll");
});
