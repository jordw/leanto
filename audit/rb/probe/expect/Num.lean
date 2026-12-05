import Probe
open Probe.Rb Probe.Num

def nats : List Nat := [0, 1, 2, 3, 7, 255, 256, 2^32 - 1, 2^53 + 1, 2^64 - 1, 2^64, 2^100 + 3]
def ints : List Int := [0, 1, -1, 2, -2, 7, -7, 3, -3, 2^64, -(2^64) - 1, 2^70 + 5]
def u8s : List UInt8 := [0, 1, 2, 7, 8, 9, 127, 128, 200, 255]
def u64s : List UInt64 := [0, 1, 63, 64, 65, 2^63, 2^64 - 1, 1234567890123456789]
def strs : List String := ["", "a", "hello", "é", "😀", "naïve ☃"]

def M := "Probe::Num"

def checks : List String := Id.run do
  let mut out := []
  for a in nats do
    out := out ++ [chk s!"natHex {a}" s!"{M}.nat_hex({rb a})" (natHex a),
      chk s!"natRepr {a}" s!"{M}.nat_repr({rb a})" (natRepr a),
      chk s!"natSucc {a}" s!"{M}.nat_succ({rb a})" (natSucc a),
      chk s!"u8OfNat {a}" s!"{M}.u8_of_nat({rb a})" (u8OfNat a),
      chk s!"u64OfNat {a}" s!"{M}.u64_of_nat({rb a})" (u64OfNat a),
      chk s!"finOfNat {a}" s!"{M}.fin_of_nat({rb a})" (finOfNat a)]
    for b in nats do
      out := out ++ [chk s!"natSub {a} {b}" s!"{M}.nat_sub({rb a}, {rb b})" (natSub a b),
        chk s!"natDiv {a} {b}" s!"{M}.nat_div({rb a}, {rb b})" (natDiv a b),
        chk s!"natMod {a} {b}" s!"{M}.nat_mod({rb a}, {rb b})" (natMod a b),
        chk s!"natXor {a} {b}" s!"{M}.nat_xor({rb a}, {rb b})" (natXor a b),
        chk s!"natMin {a} {b}" s!"{M}.nat_min({rb a}, {rb b})" (natMin a b),
        chk s!"natBle {a} {b}" s!"{M}.nat_ble({rb a}, {rb b})" (natBle a b),
        chk s!"intSubNat {a} {b}" s!"{M}.int_sub_nat({rb a}, {rb b})" (intSubNat a b)]
      if b < 300 then
        out := out ++ [chk s!"natShr {a} {b}" s!"{M}.nat_shr({rb a}, {rb b})" (natShr a b),
          chk s!"natShl {a} {b}" s!"{M}.nat_shl({rb a}, {rb b})" (natShl a b),
          chk s!"natTestBit {a} {b}" s!"{M}.nat_test_bit({rb a}, {rb b})" (natTestBit a b)]
      if b < 70 && a < 2^65 then
        out := out ++ [chk s!"natPow {a} {b}" s!"{M}.nat_pow({rb a}, {rb b})" (natPow a b)]
  for a in ints do
    out := out ++ [chk s!"intNatAbs {a}" s!"{M}.int_nat_abs({rb a})" (intNatAbs a),
      chk s!"intToNat {a}" s!"{M}.int_to_nat({rb a})" (intToNat a),
      chk s!"intSign {a}" s!"{M}.int_sign({rb a})" (intSign a),
      chk s!"intRepr {a}" s!"{M}.int_repr({rb a})" (intRepr a),
      chk s!"intNeg {a}" s!"{M}.int_neg({rb a})" (intNeg a)]
    for b in ints do
      out := out ++ [chk s!"intDiv {a} {b}" s!"{M}.int_div({rb a}, {rb b})" (intDiv a b),
        chk s!"intMod {a} {b}" s!"{M}.int_mod({rb a}, {rb b})" (intMod a b)]
    for b in [0, 1, 2, 3, 5, 8, 64] do
      out := out ++ [chk s!"intBmod {a} {b}" s!"{M}.int_bmod({rb a}, {rb b})" (intBmod a b),
        chk s!"intPow {a} {b}" s!"{M}.int_pow({rb a}, {rb b})" (intPow a b)]
  for a in u8s do
    out := out ++ [chk s!"u8Not {a}" s!"{M}.u8_not({rb a})" (u8Not a),
      chk s!"u8ToU64 {a}" s!"{M}.u8_to_u64({rb a})" (u8ToU64 a)]
    for b in u8s do
      out := out ++ [chk s!"u8Add {a} {b}" s!"{M}.u8_add({rb a}, {rb b})" (u8Add a b),
        chk s!"u8Sub {a} {b}" s!"{M}.u8_sub({rb a}, {rb b})" (u8Sub a b),
        chk s!"u8Mul {a} {b}" s!"{M}.u8_mul({rb a}, {rb b})" (u8Mul a b),
        chk s!"u8Div {a} {b}" s!"{M}.u8_div({rb a}, {rb b})" (u8Div a b),
        chk s!"u8Mod {a} {b}" s!"{M}.u8_mod({rb a}, {rb b})" (u8Mod a b),
        chk s!"u8Shl {a} {b}" s!"{M}.u8_shl({rb a}, {rb b})" (u8Shl a b),
        chk s!"u8Shr {a} {b}" s!"{M}.u8_shr({rb a}, {rb b})" (u8Shr a b)]
  for a in u64s do
    out := out ++ [chk s!"u64Not {a}" s!"{M}.u64_not({rb a})" (u64Not a),
      chk s!"u64ToU8 {a}" s!"{M}.u64_to_u8({rb a})" (u64ToU8 a),
      chk s!"u64ToU32 {a}" s!"{M}.u64_to_u32({rb a})" (u64ToU32 a),
      chk s!"u64ToNat {a}" s!"{M}.u64_to_nat({rb a})" (u64ToNat a)]
    for b in u64s do
      out := out ++ [chk s!"u64Add {a} {b}" s!"{M}.u64_add({rb a}, {rb b})" (u64Add a b),
        chk s!"u64Sub {a} {b}" s!"{M}.u64_sub({rb a}, {rb b})" (u64Sub a b),
        chk s!"u64Mul {a} {b}" s!"{M}.u64_mul({rb a}, {rb b})" (u64Mul a b),
        chk s!"u64Shl {a} {b}" s!"{M}.u64_shl({rb a}, {rb b})" (u64Shl a b),
        chk s!"u64Shr {a} {b}" s!"{M}.u64_shr({rb a}, {rb b})" (u64Shr a b),
        chk s!"u64Div {a} {b}" s!"{M}.u64_div({rb a}, {rb b})" (u64Div a b),
        chk s!"u64Mod {a} {b}" s!"{M}.u64_mod({rb a}, {rb b})" (u64Mod a b),
        chk s!"u64Xor {a} {b}" s!"{M}.u64_xor({rb a}, {rb b})" (u64Xor a b),
        chk s!"u64Lor {a} {b}" s!"{M}.u64_lor({rb a}, {rb b})" (u64Lor a b),
        chk s!"u64Land {a} {b}" s!"{M}.u64_land({rb a}, {rb b})" (u64Land a b),
        chk s!"usizeAdd {a} {b}" s!"{M}.usize_add({rb a}, {rb b})" (usizeAdd a.toUSize b.toUSize),
        chk s!"u32Mul {a} {b}" s!"{M}.u32_mul({rb a.toUInt32}, {rb b.toUInt32})" (u32Mul a.toUInt32 b.toUInt32),
        chk s!"u32Lt {a} {b}" s!"{M}.u32_lt({rb a.toUInt32}, {rb b.toUInt32})" (u32Lt a.toUInt32 b.toUInt32),
        chk s!"u16Sub {a} {b}" s!"{M}.u16_sub({rb a.toUInt16}, {rb b.toUInt16})" (u16Sub a.toUInt16 b.toUInt16)]
  for a in [0, 1, 3, 6] do
    for b in [0, 2, 5, 6] do
      let x : Fin 7 := Fin.ofNat 7 a
      let y : Fin 7 := Fin.ofNat 7 b
      out := out ++ [chk s!"finAdd {a} {b}" s!"{M}.fin_add({rb x}, {rb y})" (finAdd x y),
        chk s!"finSub {a} {b}" s!"{M}.fin_sub({rb x}, {rb y})" (finSub x y),
        chk s!"finMul {a} {b}" s!"{M}.fin_mul({rb x}, {rb y})" (finMul x y)]
  for s in strs do
    out := out ++ [chk s!"fnv {s}" s!"{M}.fnv({rb s})" (fnv s)]
  return out

#eval emit checks
