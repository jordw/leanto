// What host code sees of the generated TypeScript for Examples/ and
// Fixtures/Spike.lean. Results are Lean's, replayed in every language
// (Fixtures/Replay/Cart.lean, Fixtures/Replay/Spike.lean); this file checks
// only what a replayed case cannot.
import { test } from "node:test";

import { lastOr, sumAcc } from "./gen/Fixtures/Spike.ts";

test("self tail recursion over a host-built list runs as a loop", () => {
  // 10^6 elements: a loop that copied the tail each step would never finish,
  // and recursion would exhaust the stack
  const xs = Array.from({ length: 1_000_000 }, (_, i) => BigInt(i));
  sumAcc(xs, 0n);
  lastOr(0n, xs);
});
