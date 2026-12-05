// Harder in-place shapes (probe/Probe/Alias2.lean) against Lean.   node alias2.test.ts [out|out-merged]
import { check, n } from "./harness.ts";
const dir = process.argv[2] ?? "out-merged";
const rt = await import(`./probe/${dir}/ts/runtime.ts`);
const M = await import(`./probe/${dir}/ts/Probe/Alias2.ts`);
const C = await import(`./probe/${dir}/ts/Probe/Alias2.codec.ts`);
const T = C.TwoCodec, an = rt.listCodec(n);
check("Alias2", Object.fromEntries(["dupPush", "dupAdd", "dupLoop", "bothLoop", "swapXY", "selfAssign", "condShare"].map((f) => [f, { args: [n], r: T, fn: M[f] }]).concat([
  ["wrapKeep", { args: [n], r: rt.prodCodec(an, T), fn: M.wrapKeep }], ["arrOfTwo", { args: [n], r: rt.listCodec(T), fn: M.arrOfTwo }],
  ["retArg", { args: [an], r: T, fn: M.retArg }]])));
