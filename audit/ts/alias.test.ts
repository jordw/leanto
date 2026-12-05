// In-place updates (rw/brisk-crane's Leanto/Own.lean) against Lean, on the
// merged tree's output (run.sh merged …): probe/Probe/Alias.lean. Then the
// exported functions are called twice on the same host values, which must
// not change.   node alias.test.ts [out|out-merged]
import { check, n, plain } from "./harness.ts";
const dir = process.argv[2] ?? "out-merged";
const rt = await import(`./probe/${dir}/ts/runtime.ts`);
const M = await import(`./probe/${dir}/ts/Probe/Alias.ts`);
const C = await import(`./probe/${dir}/ts/Probe/Alias.codec.ts`);
const L = rt.listCodec, P = rt.prodCodec, St = C.StCodec, Pair = C.PairCodec, Wrap = C.WrapCodec;
const an = L(n), ann = P(an, an);
check("Alias", {
  toListThenPush: { args: [n], r: ann, fn: M.toListThenPush }, foldSwap: { args: [n], r: ann, fn: M.foldSwap },
  loopSwap: { args: [n], r: ann, fn: M.loopSwap }, twice: { args: [n], r: Pair, fn: M.twice }, inMap: { args: [n], r: ann, fn: M.inMap },
  inUnion: { args: [n], r: P(Wrap, an), fn: M.inUnion }, closure: { args: [n], r: P(n, an), fn: M.closure },
  nested: { args: [n], r: P(L(an), an), fn: M.nested }, inOption: { args: [n], r: P(rt.optionCodec(an), an), fn: M.inOption },
  pairTwice: { args: [n], r: P(ann, an), fn: M.pairTwice }, fromDefault: { args: [n], r: P(St, St), fn: M.fromDefault },
  appendKeep: { args: [n], r: ann, fn: M.appendKeep }, keepOld: { args: [n], r: L(St), fn: M.keepOld },
  setLoop: { args: [n], r: ann, fn: M.setLoop }, listToArrLocal: { args: [n], r: ann, fn: M.listToArrLocal },
  fromArray: { args: [n], r: P(L(St), St), fn: M.fromArray },
  hostRun: { args: [St, n], r: St, fn: M.hostRun }, hostPush: { args: [an, n], r: an, fn: M.hostPush },
  hostPair: { args: [Pair], r: Pair, fn: M.hostPair }, listToArr: { args: [an], r: ann, fn: M.listToArr },
  viaCallback: { args: [n], r: an, fn: (k: bigint) => M.viaCallback((i: bigint) => [i, i], k) },
});
// host values passed twice
const same = (what: string, f: () => unknown, before: () => string, after: () => string) => {
  const b0 = before(); const r1 = JSON.stringify(f(), (_, x) => typeof x === "bigint" ? `${x}` : x);
  const r2 = JSON.stringify(f(), (_, x) => typeof x === "bigint" ? `${x}` : x); const b1 = after();
  console.log(`${b0 === b1 && r1 === r2 ? "ok  " : "BAD "} ${what}${b0 === b1 ? "" : `: host value ${b0} became ${b1}`}${r1 === r2 ? "" : `: results ${r1} then ${r2}`}`);
};
const show = (v: unknown) => JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}` : x);
const s = { log: [1n], n: 1n }; same("hostRun(s, 3) twice", () => M.hostRun(s, 3n), () => show(s), () => show(s));
const a = [1n, 2n]; same("hostPush(a, 3) twice", () => M.hostPush(a, 3n), () => show(a), () => show(a));
const p = { a: s, b: s }; same("hostPair({a: s, b: s}) twice", () => M.hostPair(p), () => show(p), () => show(p));
const held = [7n]; same("viaCallback(() => held, 2) twice", () => M.viaCallback(() => held, 2n), () => show(held), () => show(held));
const xs = [1n]; same("listToArr(xs) twice", () => M.listToArr(xs), () => show(xs), () => show(xs));
