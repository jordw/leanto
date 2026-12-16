import Correctness.EndToEnd.JavaUInt

/-!
# Java's `UInt8`..`UInt64` primitives, division and `toNat`

`Rt.uintDiv`, `uintMod`, `uint64Div`, `uint64Mod`, `toNat` (Correctness/EndToEnd/JavaUInt.lean has the models and the arithmetic; the links are
split over three modules so that no one elaboration holds them all).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.EndToEnd.UInt
open Correctness.Runtime.HostJava (jlong unsignedOf)

-- `jlong` and `unsignedOf` are opened only by name: a definitional check that unfolds them
-- (`rfl` after `rw` or `unfold`) reduces `Nat.add` against `2^63` one step at a time.
attribute [local irreducible] jlong unsignedOf

theorem jlink_uint_div (w : Nat) : JUBin "div" w (jUDiv w) := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "div") rfl h
  obtain ⟨u, hu, -, -, -, hdiv, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hdiv a b ha hb]; rw [jUDiv.eq_1]
  have h1 := lt64 hw ha
  have h2 := lt64 hw hb
  have hq : a / b ≤ a := Nat.div_le_self a b
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)]; rw [Correctness.Runtime.Java.uint64Div.eq_1]
    by_cases hz : b = 0
    · subst hz; rw [Nat.div_zero, Int.natCast_zero, jlong_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [Correctness.Runtime.Java.jlong_zero_iff _ (by omega) h2]; omega)),
        Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h1, Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h2, Int.natCast_ediv]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; rw [Correctness.Runtime.Java.uintDiv.eq_1]
    rw [jlong_nat (by omega), jlong_nat (by omega), jlong_nat (by omega)]
    by_cases hz : b = 0
    · subst hz; rw [Nat.div_zero]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [beq_iff_eq]; omega)), ← Int.ofNat_tdiv]

theorem jlink_uint_mod (w : Nat) : JUBin "mod" w (jUMod w) := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "mod") rfl h
  obtain ⟨u, hu, -, -, -, -, hmod, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hmod a b ha hb]; rw [jUMod.eq_1]
  have h1 := lt64 hw ha
  have h2 := lt64 hw hb
  have hq : a % b ≤ a := Nat.mod_le a b
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)]; rw [Correctness.Runtime.Java.uint64Mod.eq_1]
    by_cases hz : b = 0
    · subst hz; rw [Nat.mod_zero, Int.natCast_zero, jlong_zero, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [Correctness.Runtime.Java.jlong_zero_iff _ (by omega) h2]; omega)),
        Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h1, Correctness.Runtime.Java.unsignedOf_jlong _ (by omega) h2, Int.natCast_emod]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; rw [Correctness.Runtime.Java.uintMod.eq_1]
    rw [jlong_nat (by omega), jlong_nat (by omega), jlong_nat (by omega)]
    by_cases hz : b = 0
    · subst hz; rw [Nat.mod_zero]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [beq_iff_eq]; omega)), ← Int.ofNat_tmod]

theorem jlink_uint_to_nat (w : Nat) : wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ v, URan (.uint w "to_nat") [.uint w a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = jUToNat w (jlong a) := by
  rintro hw a ha v ⟨ap, p, s, s', h⟩
  have h2 := arms_uint1 (o := "to_nat") rfl (evalPrim_ok _ _ _ _ _ _ _ h)
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  refine ⟨_, hv, ?_⟩
  have h1 := lt64 hw ha
  rw [jUToNat.eq_1]
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)]; unfold Correctness.Runtime.Java.uint64ToNat jlong
    split <;> omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; rw [jUValueOf.eq_1]
    rw [jlong_nat (by omega)]

-- model: `BigInteger.longValue()` is the low 64 bits of the two's-complement value, read as a
-- `long` (javadoc, "a narrowing primitive conversion" as JLS §5.1.3 defines it).
def jLongValue (n : Int) : Int := jlong n

/-- `UIntN.ofNat n`: `n.longValue()`, then `& mask` below 64 bits. -/
theorem jlink_uint_of_nat (w : Nat) : wOk w → ∀ (n : Nat) v, URan (.uint w "of_nat") [.nat n] v →
      ∃ r, v = .uint w r ∧ jlong r = jUWrap w (jLongValue n) := by
  rintro hw n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAs] at h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨hxa, -⟩ := natOf_ok hx
  cases hxa
  obtain ⟨hv, -⟩ := uintOfNat_eq hw n h2
  refine ⟨_, hv, ?_⟩
  rw [jLongValue.eq_1]
  exact wrap_tmpl hw _ _ (Int.natCast_emod _ _)

end Correctness.EndToEnd
