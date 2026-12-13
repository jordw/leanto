import Correctness.Runtime.TS
import Correctness.Runtime.Java

/-!
# Width bridges: `Int8`..`Int64` operations against the runtime functions

Lean's `Int8`, `Int16`, `Int32`, `Int64` are structures over a `BitVec` of their
width, and each operation is the `BitVec` one (`Int8.div a b` is
`a.toBitVec.sdiv b.toBitVec`, `Int8.pow` repeats `*`). Each bridge says: for
the Lean values `a b`, the `toInt` of the Lean result equals the runtime
function applied to `a.toInt`, `b.toInt` (and the width).

The generic lemmas below are stated on `BitVec w` for the four literal
widths; the per-type statements are instances, proved by unfolding only
`Int8.toBitVec`-level definitions (`rfl`).

TS bridges use the printer's wraps (`asIntN`) since its runtime functions
are unwrapped; Java bridges use the runtime functions as they are, with the
`sintSignExtend` wrap the Java printer adds. -/

namespace Correctness.Runtime.IntN

open Correctness.Runtime.HostTS

theorem range_toInt (w : Nat) (x : BitVec w) :
    -(2:Int) ^ (w - 1) ≤ x.toInt ∧ x.toInt < 2 ^ (w - 1) :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

/-! ### Generic, TS runtime -/

theorem ts_div {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x y : BitVec w) :
    asIntN w (Correctness.Runtime.TS.sintDiv x.toInt y.toInt) = (x.sdiv y).toInt := by
  have hw : 1 ≤ w := by omega
  have h := Correctness.Runtime.TS.sintDiv_correct w hw x.toInt y.toInt
    (range_toInt w x).1 (range_toInt w x).2 (range_toInt w y).1 (range_toInt w y).2
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  exact h

theorem ts_mod {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x y : BitVec w) :
    asIntN w (Correctness.Runtime.TS.sintMod x.toInt y.toInt) = (x.srem y).toInt := by
  have hw : 1 ≤ w := by omega
  have h := Correctness.Runtime.TS.sintMod_correct w hw x.toInt y.toInt
    (range_toInt w x).1 (range_toInt w x).2 (range_toInt w y).1 (range_toInt w y).2
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  exact h

theorem ts_abs {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x : BitVec w) :
    asIntN w (Correctness.Runtime.TS.sintAbs x.toInt) = (x.abs).toInt := by
  have hw : 1 ≤ w := by omega
  have h := Correctness.Runtime.TS.sintAbs_correct w hw x.toInt (range_toInt w x).1 (range_toInt w x).2
  rw [BitVec.ofInt_toInt] at h
  exact h

theorem ts_mul {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x y : BitVec w) :
    asIntN w (x.toInt * y.toInt) = (x * y).toInt := by
  have hw : 1 ≤ w := by omega
  rw [BitVec.toInt_mul, bmod_eq_asIntN w hw]

theorem ts_pow {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x : BitVec w) (n : Nat) :
    Correctness.Runtime.TS.sintPow w x.toInt n = (x ^ n).toInt := by
  have h := Correctness.Runtime.TS.sintPow_correct w hb x.toInt n
  rw [BitVec.ofInt_toInt] at h
  exact h

/-! ### Generic, Java runtime -/

theorem java_div {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x y : BitVec w) :
    Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintDivJ x.toInt y.toInt w) w = (x.sdiv y).toInt := by
  have h := Correctness.Runtime.Java.sintDiv_correct w hb x.toInt y.toInt
    (range_toInt w x).1 (range_toInt w x).2 (range_toInt w y).1 (range_toInt w y).2
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  exact h

theorem java_mod {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x y : BitVec w) :
    Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintModJ x.toInt y.toInt) w = (x.srem y).toInt := by
  have h := Correctness.Runtime.Java.sintMod_correct w hb x.toInt y.toInt
    (range_toInt w x).1 (range_toInt w x).2 (range_toInt w y).1 (range_toInt w y).2
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  exact h

theorem java_abs {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x : BitVec w) :
    Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintAbsJ x.toInt w) w = (x.abs).toInt := by
  have h := Correctness.Runtime.Java.sintAbs_correct w hb x.toInt (range_toInt w x).1 (range_toInt w x).2
  rw [BitVec.ofInt_toInt] at h
  exact h

theorem java_mul {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x y : BitVec w) :
    Correctness.Runtime.Java.sintMulJ x.toInt y.toInt w = (x * y).toInt := by
  have h := Correctness.Runtime.Java.sintMul_correct w hb x.toInt y.toInt
    (range_toInt w x).1 (range_toInt w x).2 (range_toInt w y).1 (range_toInt w y).2
  rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at h
  exact h

theorem java_pow {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x : BitVec w) (n : Nat) :
    Correctness.Runtime.Java.sintPowJ x.toInt n w = (x ^ n).toInt := by
  have h := Correctness.Runtime.Java.sintPow_correct w hb x.toInt n
  rw [BitVec.ofInt_toInt] at h
  exact h

theorem java_ofInt {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (i : Int) :
    Correctness.Runtime.Java.sintOfIntJ i w = (BitVec.ofInt w i).toInt :=
  Correctness.Runtime.Java.sintOfInt_correct w hb i

theorem java_ofNat {w : Nat} (hb : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (n : Nat) :
    Correctness.Runtime.Java.sintOfNatJ n w = (BitVec.ofNat w n).toInt :=
  Correctness.Runtime.Java.sintOfNat_correct w hb n

/-! ### Per type -/

theorem int8_pow_bv (a : Int8) (n : Nat) : (a ^ n).toBitVec = a.toBitVec ^ n := by
  induction n with
  | zero => rw [BitVec.pow_zero]; rfl
  | succ n ih => rw [show a ^ (n + 1) = a ^ n * a from rfl, BitVec.pow_succ, ← ih]; rfl

theorem int8_div_ts (a b : Int8) :
    (a / b).toInt = asIntN 8 (Correctness.Runtime.TS.sintDiv a.toInt b.toInt) :=
  (ts_div (by decide) a.toBitVec b.toBitVec).symm

theorem int8_mod_ts (a b : Int8) :
    (a % b).toInt = asIntN 8 (Correctness.Runtime.TS.sintMod a.toInt b.toInt) :=
  (ts_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int8_mul_ts (a b : Int8) :
    (a * b).toInt = asIntN 8 (a.toInt * b.toInt) :=
  (ts_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int8_abs_ts (a : Int8) :
    (Int8.abs a).toInt = asIntN 8 (Correctness.Runtime.TS.sintAbs a.toInt) :=
  (ts_abs (by decide) a.toBitVec).symm

theorem int8_pow_ts (a : Int8) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.TS.sintPow 8 a.toInt n := by
  show (a ^ n).toBitVec.toInt = _
  rw [int8_pow_bv]
  exact (ts_pow (by decide) a.toBitVec n).symm

theorem int8_div_java (a b : Int8) :
    (a / b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintDivJ a.toInt b.toInt 8) 8 :=
  (java_div (by decide) a.toBitVec b.toBitVec).symm

theorem int8_mod_java (a b : Int8) :
    (a % b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintModJ a.toInt b.toInt) 8 :=
  (java_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int8_mul_java (a b : Int8) :
    (a * b).toInt = Correctness.Runtime.Java.sintMulJ a.toInt b.toInt 8 :=
  (java_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int8_abs_java (a : Int8) :
    (Int8.abs a).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintAbsJ a.toInt 8) 8 :=
  (java_abs (by decide) a.toBitVec).symm

theorem int8_pow_java (a : Int8) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.Java.sintPowJ a.toInt n 8 := by
  show (a ^ n).toBitVec.toInt = _
  rw [int8_pow_bv]
  exact (java_pow (by decide) a.toBitVec n).symm

theorem int8_ofInt_java (i : Int) :
    (Int8.ofInt i).toInt = Correctness.Runtime.Java.sintOfIntJ i 8 :=
  (java_ofInt (w := 8) (by decide) i).symm

theorem int8_ofNat_java (n : Nat) :
    (Int8.ofNat n).toInt = Correctness.Runtime.Java.sintOfNatJ n 8 :=
  (java_ofNat (w := 8) (by decide) n).symm

theorem int16_pow_bv (a : Int16) (n : Nat) : (a ^ n).toBitVec = a.toBitVec ^ n := by
  induction n with
  | zero => rw [BitVec.pow_zero]; rfl
  | succ n ih => rw [show a ^ (n + 1) = a ^ n * a from rfl, BitVec.pow_succ, ← ih]; rfl

theorem int16_div_ts (a b : Int16) :
    (a / b).toInt = asIntN 16 (Correctness.Runtime.TS.sintDiv a.toInt b.toInt) :=
  (ts_div (by decide) a.toBitVec b.toBitVec).symm

theorem int16_mod_ts (a b : Int16) :
    (a % b).toInt = asIntN 16 (Correctness.Runtime.TS.sintMod a.toInt b.toInt) :=
  (ts_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int16_mul_ts (a b : Int16) :
    (a * b).toInt = asIntN 16 (a.toInt * b.toInt) :=
  (ts_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int16_abs_ts (a : Int16) :
    (Int16.abs a).toInt = asIntN 16 (Correctness.Runtime.TS.sintAbs a.toInt) :=
  (ts_abs (by decide) a.toBitVec).symm

theorem int16_pow_ts (a : Int16) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.TS.sintPow 16 a.toInt n := by
  show (a ^ n).toBitVec.toInt = _
  rw [int16_pow_bv]
  exact (ts_pow (by decide) a.toBitVec n).symm

theorem int16_div_java (a b : Int16) :
    (a / b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintDivJ a.toInt b.toInt 16) 16 :=
  (java_div (by decide) a.toBitVec b.toBitVec).symm

theorem int16_mod_java (a b : Int16) :
    (a % b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintModJ a.toInt b.toInt) 16 :=
  (java_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int16_mul_java (a b : Int16) :
    (a * b).toInt = Correctness.Runtime.Java.sintMulJ a.toInt b.toInt 16 :=
  (java_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int16_abs_java (a : Int16) :
    (Int16.abs a).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintAbsJ a.toInt 16) 16 :=
  (java_abs (by decide) a.toBitVec).symm

theorem int16_pow_java (a : Int16) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.Java.sintPowJ a.toInt n 16 := by
  show (a ^ n).toBitVec.toInt = _
  rw [int16_pow_bv]
  exact (java_pow (by decide) a.toBitVec n).symm

theorem int16_ofInt_java (i : Int) :
    (Int16.ofInt i).toInt = Correctness.Runtime.Java.sintOfIntJ i 16 :=
  (java_ofInt (w := 16) (by decide) i).symm

theorem int16_ofNat_java (n : Nat) :
    (Int16.ofNat n).toInt = Correctness.Runtime.Java.sintOfNatJ n 16 :=
  (java_ofNat (w := 16) (by decide) n).symm

theorem int32_pow_bv (a : Int32) (n : Nat) : (a ^ n).toBitVec = a.toBitVec ^ n := by
  induction n with
  | zero => rw [BitVec.pow_zero]; rfl
  | succ n ih => rw [show a ^ (n + 1) = a ^ n * a from rfl, BitVec.pow_succ, ← ih]; rfl

theorem int32_div_ts (a b : Int32) :
    (a / b).toInt = asIntN 32 (Correctness.Runtime.TS.sintDiv a.toInt b.toInt) :=
  (ts_div (by decide) a.toBitVec b.toBitVec).symm

theorem int32_mod_ts (a b : Int32) :
    (a % b).toInt = asIntN 32 (Correctness.Runtime.TS.sintMod a.toInt b.toInt) :=
  (ts_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int32_mul_ts (a b : Int32) :
    (a * b).toInt = asIntN 32 (a.toInt * b.toInt) :=
  (ts_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int32_abs_ts (a : Int32) :
    (Int32.abs a).toInt = asIntN 32 (Correctness.Runtime.TS.sintAbs a.toInt) :=
  (ts_abs (by decide) a.toBitVec).symm

theorem int32_pow_ts (a : Int32) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.TS.sintPow 32 a.toInt n := by
  show (a ^ n).toBitVec.toInt = _
  rw [int32_pow_bv]
  exact (ts_pow (by decide) a.toBitVec n).symm

theorem int32_div_java (a b : Int32) :
    (a / b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintDivJ a.toInt b.toInt 32) 32 :=
  (java_div (by decide) a.toBitVec b.toBitVec).symm

theorem int32_mod_java (a b : Int32) :
    (a % b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintModJ a.toInt b.toInt) 32 :=
  (java_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int32_mul_java (a b : Int32) :
    (a * b).toInt = Correctness.Runtime.Java.sintMulJ a.toInt b.toInt 32 :=
  (java_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int32_abs_java (a : Int32) :
    (Int32.abs a).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintAbsJ a.toInt 32) 32 :=
  (java_abs (by decide) a.toBitVec).symm

theorem int32_pow_java (a : Int32) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.Java.sintPowJ a.toInt n 32 := by
  show (a ^ n).toBitVec.toInt = _
  rw [int32_pow_bv]
  exact (java_pow (by decide) a.toBitVec n).symm

theorem int32_ofInt_java (i : Int) :
    (Int32.ofInt i).toInt = Correctness.Runtime.Java.sintOfIntJ i 32 :=
  (java_ofInt (w := 32) (by decide) i).symm

theorem int32_ofNat_java (n : Nat) :
    (Int32.ofNat n).toInt = Correctness.Runtime.Java.sintOfNatJ n 32 :=
  (java_ofNat (w := 32) (by decide) n).symm

theorem int64_pow_bv (a : Int64) (n : Nat) : (a ^ n).toBitVec = a.toBitVec ^ n := by
  induction n with
  | zero => rw [BitVec.pow_zero]; rfl
  | succ n ih => rw [show a ^ (n + 1) = a ^ n * a from rfl, BitVec.pow_succ, ← ih]; rfl

theorem int64_div_ts (a b : Int64) :
    (a / b).toInt = asIntN 64 (Correctness.Runtime.TS.sintDiv a.toInt b.toInt) :=
  (ts_div (by decide) a.toBitVec b.toBitVec).symm

theorem int64_mod_ts (a b : Int64) :
    (a % b).toInt = asIntN 64 (Correctness.Runtime.TS.sintMod a.toInt b.toInt) :=
  (ts_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int64_mul_ts (a b : Int64) :
    (a * b).toInt = asIntN 64 (a.toInt * b.toInt) :=
  (ts_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int64_abs_ts (a : Int64) :
    (Int64.abs a).toInt = asIntN 64 (Correctness.Runtime.TS.sintAbs a.toInt) :=
  (ts_abs (by decide) a.toBitVec).symm

theorem int64_pow_ts (a : Int64) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.TS.sintPow 64 a.toInt n := by
  show (a ^ n).toBitVec.toInt = _
  rw [int64_pow_bv]
  exact (ts_pow (by decide) a.toBitVec n).symm

theorem int64_div_java (a b : Int64) :
    (a / b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintDivJ a.toInt b.toInt 64) 64 :=
  (java_div (by decide) a.toBitVec b.toBitVec).symm

theorem int64_mod_java (a b : Int64) :
    (a % b).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintModJ a.toInt b.toInt) 64 :=
  (java_mod (by decide) a.toBitVec b.toBitVec).symm

theorem int64_mul_java (a b : Int64) :
    (a * b).toInt = Correctness.Runtime.Java.sintMulJ a.toInt b.toInt 64 :=
  (java_mul (by decide) a.toBitVec b.toBitVec).symm

theorem int64_abs_java (a : Int64) :
    (Int64.abs a).toInt = Correctness.Runtime.Java.sintSignExtend
      (Correctness.Runtime.Java.sintAbsJ a.toInt 64) 64 :=
  (java_abs (by decide) a.toBitVec).symm

theorem int64_pow_java (a : Int64) (n : Nat) :
    (a ^ n).toInt = Correctness.Runtime.Java.sintPowJ a.toInt n 64 := by
  show (a ^ n).toBitVec.toInt = _
  rw [int64_pow_bv]
  exact (java_pow (by decide) a.toBitVec n).symm

theorem int64_ofInt_java (i : Int) :
    (Int64.ofInt i).toInt = Correctness.Runtime.Java.sintOfIntJ i 64 :=
  (java_ofInt (w := 64) (by decide) i).symm

theorem int64_ofNat_java (n : Nat) :
    (Int64.ofNat n).toInt = Correctness.Runtime.Java.sintOfNatJ n 64 :=
  (java_ofNat (w := 64) (by decide) n).symm

end Correctness.Runtime.IntN
