// Depth (probe/Probe/Deep.lean): recursion shapes at 10^5 and the codecs of
// deep values. Lean (#eval) computed every result at every size.
import * as rt from "./probe/out/ts/runtime.ts";
import * as M from "./probe/out/ts/Probe/Deep.ts";
import { ChainCodec, TreeCodec } from "./probe/out/ts/Probe/Deep.codec.ts";
import { check, n, b } from "./harness.ts";
check("Deep", {
  sumChainN: { args: [n], r: n, fn: (k: bigint) => M.sumChain(M.build(k)) }, chainLenN: { args: [n], r: n, fn: (k: bigint) => M.chainLen(M.build(k)) },
  chainEq: { args: [n], r: b, fn: M.chainEq }, spineSum: { args: [n], r: n, fn: M.spineSum }, spineEq: { args: [n], r: b, fn: M.spineEq },
  sumTo: { args: [n], r: n, fn: M.sumTo }, countDown: { args: [n], r: n, fn: M.countDown },
  evens: { args: [n], r: n, fn: (k: bigint) => BigInt(M.evens(k).length) }, foldrLen: { args: [n], r: n, fn: M.foldrLen },
  mapRecSum: { args: [n], r: n, fn: M.mapRecSum }, appendRecLen: { args: [n], r: n, fn: M.appendRecLen },
  zipRecLen: { args: [n], r: n, fn: M.zipRecLen }, isEven: { args: [n], r: b, fn: M.isEven },
  listEqDeep: { args: [n], r: b, fn: M.listEqDeep }, sortDeep: { args: [n], r: n, fn: M.sortDeep },
  buildArr: { args: [n], r: n, fn: M.buildArr }, strBuild: { args: [n], r: n, fn: M.strBuild },
  build: { args: [n], r: ChainCodec, fn: M.build }, spine: { args: [n], r: TreeCodec, fn: M.spine },
});
// the codecs on deep values (Lean's encodeJson wrote a Chain 100,000 deep
// above): where do encode and decode stop, and with which error?
function depthLimit(f: (k: number) => void): string {
  let lo = 1, hi = 1 << 20;
  let err = "";
  while (lo + 1 < hi) { const mid = (lo + hi) >> 1; try { f(mid); lo = mid; } catch (e) { hi = mid; err = `${(e as Error).name}${e instanceof rt.DecodeError ? "" : " (not a DecodeError)"}`; } }
  return `${lo} (then ${err})`;
}
const chainJson = (k: number) => { let t = '{"tag":"nil"}'; for (let i = 0; i < k; i++) t = `{"tag":"link","n":"0","rest":${t}}`; return t; };
console.log("ChainCodec.encode deepest:", depthLimit((k) => ChainCodec.encode(M.build(BigInt(k)))));
console.log("JSON.parse deepest:", depthLimit((k) => JSON.parse(chainJson(k))));
console.log("ChainCodec.decode deepest:", depthLimit((k) => ChainCodec.decode(JSON.parse(chainJson(k)))));
console.log("chainEq (derived ==) at 100000:", M.chainEq(100000n));
