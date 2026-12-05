// Strings and chars (probe/Probe/Str.lean).
import * as rt from "./probe/cur/ts/runtime.ts";
import * as M from "./probe/cur/ts/Probe/Str.ts";
import { check, n, i, s, b, c, plain } from "./harness.ts";
const ls = rt.listCodec(s), lc = rt.listCodec(c), on = rt.optionCodec(n), oi = rt.optionCodec(i);
check("Str", {
  len: { args: [s], r: n, fn: M.len }, chars: { args: [s], r: lc, fn: M.chars }, trim: { args: [s], r: s, fn: M.trim },
  lt: { args: [s, s], r: b, fn: M.lt }, le: { args: [s, s], r: b, fn: M.le }, cmp: { args: [s, s], r: plain, fn: M.cmp },
  split: { args: [s, s], r: ls, fn: M.split }, repl: { args: [s, s, s], r: s, fn: M.repl },
  takeN: { args: [s, n], r: s, fn: M.takeN }, dropN: { args: [s, n], r: s, fn: M.dropN },
  revStr: { args: [s], r: s, fn: M.revStr }, isAlphaAll: { args: [s], r: b, fn: M.isAlphaAll },
  isWsAll: { args: [s], r: b, fn: M.isWsAll }, toNatQ: { args: [s], r: on, fn: M.toNatQ }, toIntQ: { args: [s], r: oi, fn: M.toIntQ },
  startsW: { args: [s, s], r: b, fn: M.startsW }, contains: { args: [s, s], r: b, fn: M.contains },
  containsC: { args: [s, c], r: b, fn: M.containsC }, intercal: { args: [s, ls], r: s, fn: M.intercal },
  pushC: { args: [s, c], r: s, fn: M.pushC }, charOf: { args: [n], r: c, fn: M.charOf }, charNat: { args: [c], r: n, fn: M.charNat },
  charLt: { args: [c, c], r: b, fn: M.charLt }, charLe: { args: [c, c], r: b, fn: M.charLe }, charUp: { args: [c], r: c, fn: M.charUp },
  charIsUpper: { args: [c], r: b, fn: M.charIsUpper }, charIsDigit: { args: [c], r: b, fn: M.charIsDigit },
  charStr: { args: [c], r: s, fn: M.charStr }, strOfNat: { args: [n], r: s, fn: M.strOfNat },
  sortStrs: { args: [ls], r: ls, fn: M.sortStrs }, maxStr: { args: [s, s], r: s, fn: M.maxStr },
  isEmptyS: { args: [s], r: b, fn: M.isEmptyS }, joinS: { args: [ls], r: s, fn: M.joinS },
  anyDigit: { args: [s], r: b, fn: M.anyDigit }, strEq: { args: [s, s], r: b, fn: M.strEq },
});
