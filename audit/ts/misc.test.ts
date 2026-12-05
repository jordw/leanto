// Partial application, identifier collisions (probe/Probe/Misc.lean).
import * as rt from "./probe/out/ts/runtime.ts";
import * as M from "./probe/out/ts/Probe/Misc.ts";
import * as C from "./probe/out/ts/Probe/Misc.codec.ts";
import { check, n, s, plain } from "./harness.ts";
const L = rt.listCodec;
const tagged = (C as any).TaggedCodec as rt.Codec<M.Tagged>, weird = (C as any).WeirdCodec as rt.Codec<M.Weird>;
check("Misc", {
  useFilterBy: { args: [n, L(n)], r: L(n), fn: M.useFilterBy }, useMapBy: { args: [L(n)], r: L(n), fn: M.useMapBy },
  useAnyBy: { args: [L(n), L(n)], r: L(n), fn: M.useAnyBy }, eraseDupsNat: { args: [L(n)], r: L(n), fn: M.eraseDupsNat },
  compose: { args: [L(n)], r: L(n), fn: M.compose }, useCurried: { args: [L(n)], r: L(n), fn: M.useCurried },
  useRt: { args: [n], r: n, fn: M.useRt }, useGlobals: { args: [n, L(n)], r: s, fn: M.useGlobals },
  useFoo: { args: [n], r: n, fn: M.useFoo }, useF: { args: [n], r: n, fn: M.useF },
  mkP: { args: [n], r: plain, fn: (k: bigint) => { const [a, b] = M.mkP(k); return [{ a: String(a.a) }, { b: (b as any).b }]; } },
  mkTagged: { args: [n], r: tagged, fn: M.mkTagged }, tagSum: { args: [tagged], r: n, fn: M.tagSum },
  mkWeird: { args: [n], r: weird, fn: M.mkWeird }, weirdSum: { args: [weird], r: n, fn: M.weirdSum },
  weirdRoundTrip: { args: [n], r: n, fn: M.weirdRoundTrip },
  locals: { args: Array(11).fill(n), r: n, fn: M.locals },
  unbox: { args: [n], r: n, fn: (k: bigint) => M.unbox(M.boxIt(k)) }, useTwo: { args: [n], r: n, fn: M.useTwo },
});
