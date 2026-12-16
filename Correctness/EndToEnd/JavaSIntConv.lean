import Correctness.EndToEnd.JavaSIntW

/-!
# Java's `Int64` division and remainder, and the `IntN` conversions (link 4)

`Rt.sintDiv(a, b, 64)`, `Rt.sintMod(a, b, 64)` (no sign extension at 64 bits); at every
width `BigInteger.valueOf(a)` (`to_int`), `BigInteger.valueOf(Rt.sintToNat(a, w))`
(`to_nat`), `Rt.sintOfNat(n, w)`, `Rt.sintOfInt(i, w)`; and `Rt.sintSignExtend(a, t)`
for `IntS` to `IntT`. Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Correctness.Runtime.HostJava (jlong)

attribute [local irreducible] jlong

theorem range64 {a : Int} (h : JSRange 64 a) : -9223372036854775808 ≤ a ∧ a < 9223372036854775808 := by
  have e : ((2 ^ (64 - 1) : Nat) : Int) = 9223372036854775808 := rfl
  unfold JSRange at h; rw [e] at h; exact h

theorem jSE8 (x : Int) : jSintSignExtend x 8 = jNarrow 8 x := by simp [jSintSignExtend]
theorem jSE16 (x : Int) : jSintSignExtend x 16 = jNarrow 16 x := by simp [jSintSignExtend]
theorem jSE32 (x : Int) : jSintSignExtend x 32 = jNarrow 32 x := by simp [jSintSignExtend]

theorem jlong_small {a : Int} (h1 : -9223372036854775808 ≤ a) (h2 : a < 9223372036854775808) : jlong a = a := by
  unfold jlong; omega

theorem jlink_sint64_div : JSBin "div" fun x y => jSintSignExtend (jSintDiv x y 64) 64 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "div") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a) / (Int64.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  dsimp only
  rw [Int64.toInt_div, ofInt64 ha, ofInt64 hb, jSintSignExtend64, bmod64_eq]
  unfold jSintDiv
  by_cases hb0 : b = 0
  · subst hb0
    rw [Int.tdiv_zero, ite_eq_left_of_eq_true _ _ (eq_true (by simp [jLEq]))]
    exact jlong_small (by decide) (by decide)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [jLEq] using hb0))]
    by_cases hm : a = -9223372036854775808 ∧ b = -1
    · obtain ⟨rfl, rfl⟩ := hm
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, by simp [jLEq], by simp [jLEq]⟩),
        show (-9223372036854775808 : Int).tdiv (-1) = 9223372036854775808 from by decide]
      unfold jlong; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hm ⟨by simpa [jLEq] using hc.2.1,
        by simpa [jLEq] using hc.2.2⟩)), jLDiv]

theorem jlink_sint64_mod : JSBin "mod" fun x y => jSintSignExtend (jSintMod x y 64) 64 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "mod") [.sint 64 a, .sint 64 b]) p s =
      .ok (.sint 64 ((Int64.ofInt a) % (Int64.ofInt b)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  dsimp only
  rw [Int64.toInt_mod, ofInt64 ha, ofInt64 hb, jSintSignExtend64]
  unfold jSintMod jLRem jLEq
  by_cases hb0 : b = 0
  · subst hb0; simp
  · simp [hb0]

theorem jlink_sint8_to_int : JSToInt 8 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "to_int") [.sint 8 a]) p s = .ok (.int a, s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint8_to_nat : JSToNat 8 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "to_nat") [.sint 8 a]) p s =
      .ok (.nat (Int8.ofInt a).toInt.toNat, s) := rfl
  rw [e] at h
  refine ⟨_, (Prod.mk.inj (Except.ok.inj h)).1.symm, ?_⟩
  rw [ofInt8 ha]
  unfold jUValueOf jSintToNat jULtL
  by_cases h0 : a < 0
  · simp [h0]; omega
  · simp [h0]; omega

theorem jlink_sint8_of_nat : JSOfNat 8 := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "of_nat") [.nat n]) p s =
      .ok (.sint 8 (Int8.ofInt (Int.ofNat n)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt, show Int8.size = 2 ^ 8 from rfl, jSintOfNat]
  rw [jSE8, jLongValue.eq_1, narrow_jlong8]
  simp

theorem jlink_sint8_of_int : JSOfInt 8 := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "of_int") [a]) p s =
      .ok (.sint 8 (Int8.ofInt x).toInt, s) := by
    rcases hx with rfl | ⟨n, rfl, rfl⟩ <;> rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt, show Int8.size = 2 ^ 8 from rfl, jSintOfInt]
  rw [jSE8, jLongValue.eq_1, narrow_jlong8]

theorem jlink_sint8_to_sint8 : JSConv 8 8 "to_sint8" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "to_sint8") [.sint 8 a]) p s =
      .ok (.sint 8 (Int8.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt]
  rw [show Int8.size = 2 ^ 8 from rfl, ← narrow8, jSE8]

theorem jlink_sint8_to_sint16 : JSConv 8 16 "to_sint16" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "to_sint16") [.sint 8 a]) p s =
      .ok (.sint 16 (Int16.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt]
  rw [show Int16.size = 2 ^ 16 from rfl, ← narrow16, jSE16]

theorem jlink_sint8_to_sint32 : JSConv 8 32 "to_sint32" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "to_sint32") [.sint 8 a]) p s =
      .ok (.sint 32 (Int32.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt]
  rw [show Int32.size = 2 ^ 32 from rfl, ← narrow32, jSE32]

theorem jlink_sint8_to_sint64 : JSConv 8 64 "to_sint64" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 8 "to_sint64") [.sint 8 a]) p s =
      .ok (.sint 64 (Int64.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt]
  rw [show Int64.size = 2 ^ 64 from rfl, bmod64_eq, jSintSignExtend64]
  have := range8 ha
  exact jlong_small (by omega) (by omega)

theorem jlink_sint16_to_int : JSToInt 16 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "to_int") [.sint 16 a]) p s = .ok (.int a, s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint16_to_nat : JSToNat 16 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "to_nat") [.sint 16 a]) p s =
      .ok (.nat (Int16.ofInt a).toInt.toNat, s) := rfl
  rw [e] at h
  refine ⟨_, (Prod.mk.inj (Except.ok.inj h)).1.symm, ?_⟩
  rw [ofInt16 ha]
  unfold jUValueOf jSintToNat jULtL
  by_cases h0 : a < 0
  · simp [h0]; omega
  · simp [h0]; omega

theorem jlink_sint16_of_nat : JSOfNat 16 := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "of_nat") [.nat n]) p s =
      .ok (.sint 16 (Int16.ofInt (Int.ofNat n)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt, show Int16.size = 2 ^ 16 from rfl, jSintOfNat]
  rw [jSE16, jLongValue.eq_1, narrow_jlong16]
  simp

theorem jlink_sint16_of_int : JSOfInt 16 := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "of_int") [a]) p s =
      .ok (.sint 16 (Int16.ofInt x).toInt, s) := by
    rcases hx with rfl | ⟨n, rfl, rfl⟩ <;> rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt, show Int16.size = 2 ^ 16 from rfl, jSintOfInt]
  rw [jSE16, jLongValue.eq_1, narrow_jlong16]

theorem jlink_sint16_to_sint8 : JSConv 16 8 "to_sint8" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "to_sint8") [.sint 16 a]) p s =
      .ok (.sint 8 (Int8.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt]
  rw [show Int8.size = 2 ^ 8 from rfl, ← narrow8, jSE8]

theorem jlink_sint16_to_sint16 : JSConv 16 16 "to_sint16" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "to_sint16") [.sint 16 a]) p s =
      .ok (.sint 16 (Int16.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt]
  rw [show Int16.size = 2 ^ 16 from rfl, ← narrow16, jSE16]

theorem jlink_sint16_to_sint32 : JSConv 16 32 "to_sint32" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "to_sint32") [.sint 16 a]) p s =
      .ok (.sint 32 (Int32.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt]
  rw [show Int32.size = 2 ^ 32 from rfl, ← narrow32, jSE32]

theorem jlink_sint16_to_sint64 : JSConv 16 64 "to_sint64" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 16 "to_sint64") [.sint 16 a]) p s =
      .ok (.sint 64 (Int64.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt]
  rw [show Int64.size = 2 ^ 64 from rfl, bmod64_eq, jSintSignExtend64]
  have := range16 ha
  exact jlong_small (by omega) (by omega)

theorem jlink_sint32_to_int : JSToInt 32 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "to_int") [.sint 32 a]) p s = .ok (.int a, s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint32_to_nat : JSToNat 32 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "to_nat") [.sint 32 a]) p s =
      .ok (.nat (Int32.ofInt a).toInt.toNat, s) := rfl
  rw [e] at h
  refine ⟨_, (Prod.mk.inj (Except.ok.inj h)).1.symm, ?_⟩
  rw [ofInt32 ha]
  unfold jUValueOf jSintToNat jULtL
  by_cases h0 : a < 0
  · simp [h0]; omega
  · simp [h0]; omega

theorem jlink_sint32_of_nat : JSOfNat 32 := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "of_nat") [.nat n]) p s =
      .ok (.sint 32 (Int32.ofInt (Int.ofNat n)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt, show Int32.size = 2 ^ 32 from rfl, jSintOfNat]
  rw [jSE32, jLongValue.eq_1, narrow_jlong32]
  simp

theorem jlink_sint32_of_int : JSOfInt 32 := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "of_int") [a]) p s =
      .ok (.sint 32 (Int32.ofInt x).toInt, s) := by
    rcases hx with rfl | ⟨n, rfl, rfl⟩ <;> rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt, show Int32.size = 2 ^ 32 from rfl, jSintOfInt]
  rw [jSE32, jLongValue.eq_1, narrow_jlong32]

theorem jlink_sint32_to_sint8 : JSConv 32 8 "to_sint8" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "to_sint8") [.sint 32 a]) p s =
      .ok (.sint 8 (Int8.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt]
  rw [show Int8.size = 2 ^ 8 from rfl, ← narrow8, jSE8]

theorem jlink_sint32_to_sint16 : JSConv 32 16 "to_sint16" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "to_sint16") [.sint 32 a]) p s =
      .ok (.sint 16 (Int16.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt]
  rw [show Int16.size = 2 ^ 16 from rfl, ← narrow16, jSE16]

theorem jlink_sint32_to_sint32 : JSConv 32 32 "to_sint32" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "to_sint32") [.sint 32 a]) p s =
      .ok (.sint 32 (Int32.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt]
  rw [show Int32.size = 2 ^ 32 from rfl, ← narrow32, jSE32]

theorem jlink_sint32_to_sint64 : JSConv 32 64 "to_sint64" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 32 "to_sint64") [.sint 32 a]) p s =
      .ok (.sint 64 (Int64.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt]
  rw [show Int64.size = 2 ^ 64 from rfl, bmod64_eq, jSintSignExtend64]
  have := range32 ha
  exact jlong_small (by omega) (by omega)

theorem jlink_sint64_to_int : JSToInt 64 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "to_int") [.sint 64 a]) p s = .ok (.int a, s) := rfl
  rw [e] at h
  exact (Prod.mk.inj (Except.ok.inj h)).1.symm

theorem jlink_sint64_to_nat : JSToNat 64 := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "to_nat") [.sint 64 a]) p s =
      .ok (.nat (Int64.ofInt a).toInt.toNat, s) := rfl
  rw [e] at h
  refine ⟨_, (Prod.mk.inj (Except.ok.inj h)).1.symm, ?_⟩
  rw [ofInt64 ha]
  unfold jUValueOf jSintToNat jULtL
  by_cases h0 : a < 0
  · simp [h0]; omega
  · simp [h0]; omega

theorem jlink_sint64_of_nat : JSOfNat 64 := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "of_nat") [.nat n]) p s =
      .ok (.sint 64 (Int64.ofInt (Int.ofNat n)).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt, show Int64.size = 2 ^ 64 from rfl, jSintOfNat]
  rw [jSintSignExtend64, jLongValue.eq_1, bmod64_eq]
  simp

theorem jlink_sint64_of_int : JSOfInt 64 := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "of_int") [a]) p s =
      .ok (.sint 64 (Int64.ofInt x).toInt, s) := by
    rcases hx with rfl | ⟨n, rfl, rfl⟩ <;> rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt, show Int64.size = 2 ^ 64 from rfl, jSintOfInt]
  rw [jSintSignExtend64, jLongValue.eq_1, bmod64_eq]

theorem jlink_sint64_to_sint8 : JSConv 64 8 "to_sint8" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "to_sint8") [.sint 64 a]) p s =
      .ok (.sint 8 (Int8.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 8) ?_
  rw [Int8.toInt_ofInt]
  rw [show Int8.size = 2 ^ 8 from rfl, ← narrow8, jSE8]

theorem jlink_sint64_to_sint16 : JSConv 64 16 "to_sint16" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "to_sint16") [.sint 64 a]) p s =
      .ok (.sint 16 (Int16.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 16) ?_
  rw [Int16.toInt_ofInt]
  rw [show Int16.size = 2 ^ 16 from rfl, ← narrow16, jSE16]

theorem jlink_sint64_to_sint32 : JSConv 64 32 "to_sint32" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "to_sint32") [.sint 64 a]) p s =
      .ok (.sint 32 (Int32.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 32) ?_
  rw [Int32.toInt_ofInt]
  rw [show Int32.size = 2 ^ 32 from rfl, ← narrow32, jSE32]

theorem jlink_sint64_to_sint64 : JSConv 64 64 "to_sint64" := by
  rintro a ha v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have e : runM (evalPrimArms ap (.sint 64 "to_sint64") [.sint 64 a]) p s =
      .ok (.sint 64 (Int64.ofInt a).toInt, s) := rfl
  rw [e] at h
  rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  refine congrArg (Val.sint 64) ?_
  rw [Int64.toInt_ofInt]
  rw [show Int64.size = 2 ^ 64 from rfl, bmod64_eq, jSintSignExtend64]
  have := range64 ha
  exact jlong_small (by omega) (by omega)

end Correctness.EndToEnd
