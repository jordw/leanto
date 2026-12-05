// Numbers (probe/Probe/Num.lean): Int division, UIntN, USize, Fin, shifts.
import * as M from "./probe/out/ts/Probe/Num.ts";
import { check, n, i, b, u, plain } from "./harness.ts";
const u8 = u(8), u16 = u(16), u32 = u(32), u64 = u(64);
check("Num", {
  ediv: { args: [i, i], r: i, fn: M.ediv }, emod: { args: [i, i], r: i, fn: M.emod },
  bmod: { args: [i, n], r: i, fn: M.bmod }, ipow: { args: [i, n], r: i, fn: M.ipow },
  hex: { args: [n], r: plain, fn: M.hex }, u8ofNat: { args: [n], r: u8, fn: M.u8ofNat },
  u64ofNat: { args: [n], r: u64, fn: M.u64ofNat }, finOfNat: { args: [n], r: n, fn: M.finOfNat },
  ntestBit: { args: [n, n], r: b, fn: M.ntestBit }, natShr: { args: [n, n], r: n, fn: M.natShr },
  natShl: { args: [n, n], r: n, fn: M.natShl }, natLxor: { args: [n, n], r: n, fn: M.natLxor },
  natCmp: { args: [n, n], r: plain, fn: M.natCmp }, isign: { args: [i], r: i, fn: M.isign },
  irepr: { args: [i], r: plain, fn: M.irepr }, intToNat: { args: [i], r: n, fn: M.intToNat },
  intNeg: { args: [i], r: i, fn: M.intNeg }, intMax: { args: [i, i], r: i, fn: M.intMax },
  mixed: { args: [n, i], r: i, fn: M.mixed },
  u8add: { args: [u8, u8], r: u8, fn: M.u8add }, u8sub: { args: [u8, u8], r: u8, fn: M.u8sub },
  u8mul: { args: [u8, u8], r: u8, fn: M.u8mul }, u8shl: { args: [u8, u8], r: u8, fn: M.u8shl },
  u8shr: { args: [u8, u8], r: u8, fn: M.u8shr }, u8xor: { args: [u8, u8], r: u8, fn: M.u8xor },
  u8decEq: { args: [u8, u8], r: b, fn: M.u8decEq }, u8lt: { args: [u8, u8], r: b, fn: M.u8lt },
  u8not: { args: [u8], r: u8, fn: M.u8not }, u8toU64: { args: [u8], r: u64, fn: M.u8toU64 },
  u64toU8: { args: [u64], r: u8, fn: M.u64toU8 }, u64mul: { args: [u64, u64], r: u64, fn: M.u64mul },
  u64div: { args: [u64, u64], r: u64, fn: M.u64div }, u64mod: { args: [u64, u64], r: u64, fn: M.u64mod },
  u64land: { args: [u64, u64], r: u64, fn: M.u64land }, u32toNatSub: { args: [u32], r: n, fn: M.u32toNatSub },
  u16shlBig: { args: [u16, u16], r: u16, fn: M.u16shlBig },
  usizeAdd: { args: [u64, u64], r: plain, fn: (a: bigint, c: bigint) => String(M.usizeAdd(a, c)) },
  u32ofNatLit: { args: [], r: u32, fn: M.u32ofNatLit }, u8lit: { args: [], r: u8, fn: M.u8lit },
  finLast: { args: [], r: n, fn: M.finLast },
  finAdd: { args: [n, n], r: n, fn: M.finAdd }, finSub: { args: [n, n], r: n, fn: M.finSub },
  finMul: { args: [n, n], r: n, fn: M.finMul },
});
