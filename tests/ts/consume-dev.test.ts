// The development checks of consuming entry points (`stepConsume`): with
// LEANTO_DEV=1 the runtime records each consumed argument and throws a
// `ConsumedError` when one is passed to a consuming function again (its
// arrays may have been updated in place since). The expected states are
// Lean's (tests/vectors/hoststep.json).
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

// the runtime reads LEANTO_DEV when it loads: set it first, import after
process.env["LEANTO_DEV"] = "1";
const rt = await import("./gen/runtime.ts");
const hs = await import("./gen/Fixtures/HostStep.ts");

interface Case { events: string[]; step: { log: string[]; count: string } }
const cases: Case[] = JSON.parse(readFileSync(new URL("../vectors/hoststep.json", import.meta.url), "utf8"));
const lean = (es: string) => cases.find((c) => c.events.join(",") === es)!.step;
const logJ = (s: { log: readonly bigint[]; count: bigint }) => ({ log: s.log.map(String), count: String(s.count) });

const isConsumed = (what: string) => (e: unknown) => {
  assert.ok(e instanceof rt.ConsumedError);
  assert.equal(e.name, "ConsumedError");
  assert.match(e.message, new RegExp(`^leanto: ${what} was consumed already`));
  return true;
};

test("a consumed state passed again throws ConsumedError", () => {
  const s0 = { log: [], count: 0n };
  const s1 = hs.stepConsume(s0, 1n);
  assert.throws(() => hs.stepConsume(s0, 2n), isConsumed("stepConsume: s"));
  // the state it returned is the one to use
  assert.deepStrictEqual(logJ(hs.stepConsume(hs.stepConsume(s1, 2n), 3n)), lean("1,2,3"));
  // any consuming function checks: a pair result, an array argument
  const [t1] = hs.stepOutConsume({ log: [], count: 0n }, 1n);
  hs.stepOutConsume(t1, 2n);
  assert.throws(() => hs.stepOutConsume(t1, 3n), isConsumed("stepOutConsume: s"));
  const xs: bigint[] = [];
  hs.pushEventConsume(xs, 1n);
  assert.throws(() => hs.pushEventConsume(xs, 2n), isConsumed("pushEventConsume: xs"));
});

test("an argument returned unchanged can be passed on", () => {
  // `0` returns the state itself (`step`), inside a pair (`stepOut`), or the
  // array itself (`pushEvent`): the caller owns it again
  let s = { log: [], count: 0n } as Parameters<typeof hs.stepConsume>[0];
  for (const e of [0n, 0n, 5n, 0n, 6n]) s = hs.stepConsume(s, e);
  assert.deepStrictEqual(logJ(s), lean("0,0,5,0,6"));
  let t = { log: [], count: 0n } as Parameters<typeof hs.stepOutConsume>[0];
  for (const e of [0n, 0n, 5n, 0n, 6n]) t = hs.stepOutConsume(t, e)[0];
  assert.deepStrictEqual(logJ(t), lean("0,0,5,0,6"));
  let xs: readonly bigint[] = [];
  for (const e of [0n, 0n, 5n, 0n, 6n]) xs = hs.pushEventConsume(xs, e);
  assert.deepStrictEqual(xs.map(String), lean("0,0,5,0,6").log);
});

test("checks can be turned off, and plain functions are not checked", () => {
  const s0 = { log: [], count: 0n };
  hs.stepConsume(s0, 1n);
  // only consuming functions check their arguments
  assert.doesNotThrow(() => hs.step(s0, 2n));
  rt.setDevChecks(false);
  try {
    assert.doesNotThrow(() => hs.stepConsume(s0, 2n));
  } finally {
    rt.setDevChecks(true);
  }
});
