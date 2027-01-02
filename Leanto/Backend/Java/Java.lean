import Leanto.Backend.Java.HostJava
import Leanto.Backend.TypeScript.TS

/-!
# Rt.java (JavaRtTree.lean): the arithmetic cores equal Lean's primitives

Each method is written over the host model in `Leanto/Backend/Java/HostJava.lean`;
JavaRtProof.lean proves that the runtime's own tree gives the same. Covers `natSub`, `natDiv`, `natMod`,
`intDiv`, and `intMod` on `BigInteger`.
-/

namespace Correctness.Runtime.Java

open Correctness.Runtime.HostJava

/-- J1 corollary: a `long` already in range is its own value. -/
theorem jlong_of_range (x : Int) (h1 : -9223372036854775808 ≤ x) (h2 : x < 9223372036854775808) :
    jlong x = x := by
  unfold jlong
  omega

/-! ## `Nat` and `Int` on `BigInteger` (J5) -/

/-- `natSub`: `Nat` subtraction truncates at zero. -/
def natSub (a b : Int) : Int := if a > b then a - b else 0

theorem natSub_correct (a b : Nat) : natSub a b = ((a - b : Nat) : Int) := by
  unfold natSub
  split <;> omega

/-- `natDiv`: zero for a zero divisor; `long` division when both operands fit (their
`bitLength` below 64, that is below `2^63` for a nonnegative value). -/
def natDiv (a b : Int) : Int :=
  if b = 0 then 0
  else if a < 9223372036854775808 ∧ b < 9223372036854775808 then jdiv a b
  else a.tdiv b

theorem natDiv_correct (a b : Nat) : natDiv a b = ((a / b : Nat) : Int) := by
  unfold natDiv
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right (show ¬ ((b : Int) = 0) by omega)]
    by_cases hf : (a : Int) < 9223372036854775808 ∧ (b : Int) < 9223372036854775808
    · rw [ite_eq_left hf]
      unfold jdiv
      rw [← Int.ofNat_tdiv]
      have hq : a / b ≤ a := Nat.div_le_self _ _
      generalize a / b = q at hq ⊢
      exact jlong_of_range _ (by omega) (by omega)
    · rw [ite_eq_right hf, Int.ofNat_tdiv]

/-- `natMod`: modulo zero is the dividend. -/
def natMod (a b : Int) : Int :=
  if b = 0 then a
  else if a < 9223372036854775808 ∧ b < 9223372036854775808 then jrem a b
  else a % b

theorem natMod_correct (a b : Nat) : natMod a b = ((a % b : Nat) : Int) := by
  unfold natMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right (show ¬ ((b : Int) = 0) by omega)]
    by_cases hf : (a : Int) < 9223372036854775808 ∧ (b : Int) < 9223372036854775808
    · rw [ite_eq_left hf]
      unfold jrem
      rw [← Int.ofNat_tmod]
    · rw [ite_eq_right hf]
      norm_cast

/-- `intDiv`: Euclidean division, transcribed with J5. Its body is `TS.intDiv`'s
(the same algorithm), so its proof is `TS.intDiv_correct`. -/
def intDiv (a b : Int) : Int :=
  if b = 0 then 0
  else
    let q := a.tdiv b
    if 0 ≤ a.tmod b then q
    else if 0 < b then q - 1
    else q + 1

theorem intDiv_correct (a b : Int) : intDiv a b = a / b :=
  Correctness.Runtime.TS.intDiv_correct a b

/-- `intMod`: `BigInteger.mod(|b|)` for a nonzero divisor, the dividend for zero. -/
def intMod (a b : Int) : Int := if b = 0 then a else a % (b.natAbs : Int)

theorem intMod_correct (a b : Int) : intMod a b = a % b := by
  unfold intMod
  by_cases hb : b = 0
  · subst hb; simp
  · rw [ite_eq_right hb]
    by_cases h : b < 0
    · have h' : (b.natAbs : Int) = -b := by omega
      rw [h', Int.emod_neg]
    · have h' : (b.natAbs : Int) = b := by omega
      rw [h']

end Correctness.Runtime.Java
