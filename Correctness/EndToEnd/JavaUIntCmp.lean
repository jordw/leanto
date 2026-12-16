import Correctness.EndToEnd.JavaUInt

/-!
# Java's `UInt8`..`UInt64` primitives, comparisons

`==`, `<`, `<=` (Correctness/EndToEnd/JavaUInt.lean has the models and the arithmetic; the links are
split over three modules so that no one elaboration holds them all).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.EndToEnd.UInt
open Correctness.Runtime.HostJava (jlong unsignedOf)

-- `jlong` and `unsignedOf` are opened only by name: a definitional check that unfolds them
-- (`rfl` after `rw` or `unfold`) reduces `Nat.add` against `2^63` one step at a time.
attribute [local irreducible] jlong unsignedOf

theorem jlink_uint_eq (w : Nat) : JURel "eq" w fun x y => decide (x = y) := by
  simp only [JUBin, JURel]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "eq") rfl h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.bool (decide (a = b)) = _
  have h1 := lt64 hw ha
  have h2 := lt64 hw hb
  apply congrArg Val.bool
  rw [decide_eq_decide]
  constructor
  · rintro rfl; rfl
  · exact jlong_inj (by omega) (by omega)

theorem jlink_uint_lt (w : Nat) : JURel "lt" w (jULt w) := by
  simp only [JUBin, JURel]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "lt") rfl h
  obtain ⟨u, hu, -, -, -, -, -, hlt, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hlt a b ha hb]; apply congrArg Val.bool; rw [jULt.eq_1]
  have h1 := lt64 hw ha
  have h2 := lt64 hw hb
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)]; rw [jCmpU.eq_1, jULtL.eq_1]
    rw [Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h1, Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h2, decide_eq_decide]
    split <;> (try split) <;> constructor <;> intro <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne), jULtL.eq_1, jlong_nat (by omega), jlong_nat (by omega),
      decide_eq_decide]
    omega

theorem jlink_uint_le (w : Nat) : JURel "le" w (jULe w) := by
  simp only [JUBin, JURel]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "le") rfl h
  obtain ⟨u, hu, -, -, -, -, -, -, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rw [hle a b ha hb]; apply congrArg Val.bool; rw [jULe.eq_1]
  have h1 := lt64 hw ha
  have h2 := lt64 hw hb
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)]; rw [jCmpU.eq_1, jULeL.eq_1]
    rw [Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h1, Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h2, decide_eq_decide]
    split <;> (try split) <;> constructor <;> intro <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne), jULeL.eq_1, jlong_nat (by omega), jlong_nat (by omega),
      decide_eq_decide]
    omega

end Correctness.EndToEnd
