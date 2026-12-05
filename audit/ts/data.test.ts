// Compound values (probe/Probe/Data.lean): equality, ordering, map keys,
// nested Option, Except, panics.
import * as rt from "./probe/out/ts/runtime.ts";
import * as M from "./probe/out/ts/Probe/Data.ts";
import { PtCodec as P, ShapeCodec as S, ColorCodec as C, KeyCodec as K } from "./probe/out/ts/Probe/Data.codec.ts";
import { check, n, s, b, plain } from "./harness.ts";
const L = rt.listCodec, pr = rt.prodCodec, on = rt.optionCodec(n), oon = rt.boxedOptionCodec(on);
const ns = pr(n, s);
check("Data", {
  ptEq: { args: [P, P], r: b, fn: M.ptEq }, ptCmp: { args: [P, P], r: plain, fn: M.ptCmp }, maxPt: { args: [P, P], r: P, fn: M.maxPt },
  shapeEq: { args: [S, S], r: b, fn: M.shapeEq }, shapeCmp: { args: [S, S], r: plain, fn: M.shapeCmp },
  listCmp: { args: [L(n), L(n)], r: plain, fn: M.listCmp }, pairEq: { args: [ns, ns], r: b, fn: M.pairEq },
  optEq: { args: [oon, oon], r: b, fn: M.optEq }, listEq: { args: [L(P), L(P)], r: b, fn: M.listEq },
  memPt: { args: [P, L(P)], r: b, fn: M.memPt }, idxOf: { args: [P, L(P)], r: n, fn: M.idxOf },
  memPair: { args: [pr(n, n), L(pr(n, n))], r: b, fn: M.memPair }, eraseDup: { args: [L(P)], r: L(P), fn: M.eraseDup },
  sortPts: { args: [L(P)], r: L(P), fn: M.sortPts }, countKeys: { args: [L(K)], r: n, fn: M.countKeys },
  lookupKey: { args: [L(K), K], r: on, fn: M.lookupKey }, pairMap: { args: [L(pr(ns, n)), ns], r: n, fn: M.pairMap },
  strKeyMap: { args: [L(s), s], r: n, fn: M.strKeyMap }, mapOfMap: { args: [L(pr(n, n)), n], r: oon, fn: M.mapOfMap },
  setEqP: { args: [L(P), L(P)], r: b, fn: M.setEqP }, mapErase: { args: [L(pr(P, n)), P], r: n, fn: M.mapErase },
  oo: { args: [n], r: oon, fn: M.oo }, ooGet: { args: [n], r: n, fn: M.ooGet },
  exc: { args: [n], r: rt.exceptCodec(s, oon), fn: M.exc }, excBind: { args: [n], r: rt.exceptCodec(s, n), fn: M.excBind },
  unitOpt: { args: [b], r: rt.boxedOptionCodec(rt.unitCodec), fn: M.unitOpt }, listOO: { args: [L(n)], r: L(oon), fn: M.listOO },
  headOO: { args: [L(n)], r: rt.boxedOptionCodec(oon), fn: M.headOO },
  optBind: { args: [on, on], r: on, fn: M.optBind }, orElse: { args: [on, on], r: on, fn: M.orElse },
  getBangOpt: { args: [rt.optionCodec(P)], r: P, fn: M.getBangOpt }, headBang: { args: [L(P)], r: P, fn: M.headBang },
  arrBang: { args: [L(S), n], r: S, fn: M.arrBang }, arrSetBang: { args: [L(n), n], r: L(n), fn: M.arrSetBang },
  panicky: { args: [n], r: n, fn: M.panicky }, defaultKey: { args: [], r: K, fn: M.defaultKey },
  listGetBang: { args: [L(C), n], r: C, fn: M.listGetBang }, eraseIdxBang: { args: [L(n), n], r: L(n), fn: M.eraseIdxBang },
});
