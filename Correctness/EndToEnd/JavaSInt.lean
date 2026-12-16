import Correctness.EndToEnd.JavaUInt

/-!
# Java's `Int64` primitives: the `long` templates return what `evalPrim` returns (link 4)

An `IntN` value is the `long` of its number (Correctness/Runtime/HostJava.lean, J1). The
printer's templates (`Leanto/Backend/Java.lean`, `sintPrim`): `Rt.sintSignExtend(a + b, 64)`
and likewise for `-`, `*`; `==`, `<`, `<=` on `long`. Linked at 64 bits: the IR evaluator
computes in Lean's `Int64` (`sops`), whose results are the `bmod 2^64` of the exact ones
(`Int64.toInt_add`, ...), and a `long` operator's result is the same residue (`bmod64_eq`).
Part of Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Correctness.Runtime.HostJava (jlong)

/- source: runtime/java/leanto/rt/Rt.java
  public static long sintSignExtend(long v, int bits) {
    return switch (bits) {
      case 8 -> (long) (byte) v;
      case 16 -> (long) (short) v;
      case 32 -> (long) (int) v;
      default -> v;
    };
-/
-- model: the narrowing casts `(byte)`, `(short)`, `(int)` keep the low 8, 16, 32 bits as a
-- two's-complement value, and the widening `(long)` keeps the value (JLS §5.1.3, §5.1.2).
def jNarrow (bits : Nat) (v : Int) : Int :=
  (v + (2 ^ (bits - 1) : Nat)) % (2 ^ bits : Nat) - (2 ^ (bits - 1) : Nat)

/-- `Rt.sintSignExtend`. -/
def jSintSignExtend (v : Int) (bits : Nat) : Int :=
  if bits = 8 then jNarrow 8 v else if bits = 16 then jNarrow 16 v
  else if bits = 32 then jNarrow 32 v else v

/-- A value of `Int64`: within `long`'s range. -/
def JLong (a : Int) : Prop := -9223372036854775808 ≤ a ∧ a < 9223372036854775808

/-- A binary `Int64` primitive is the template `f` on the `long`s. -/
def JSBin (op : String) (f : Int → Int → Int) : Prop :=
  ∀ (a b : Int), JLong a → JLong b → ∀ v, URan (.sint 64 op) [.sint 64 a, .sint 64 b] v → v = .sint 64 (f a b)

/-- An `Int64` comparison is the template `f` on the `long`s. -/
def JSRel (op : String) (f : Int → Int → Bool) : Prop :=
  ∀ (a b : Int), JLong a → JLong b → ∀ v, URan (.sint 64 op) [.sint 64 a, .sint 64 b] v → v = .bool (f a b)

theorem bmod64_eq (x : Int) : x.bmod (2 ^ 64) = jlong x := by
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from by decide]
  unfold Int.bmod jlong
  show (if x % 18446744073709551616 < (18446744073709551616 + 1) / 2 then x % 18446744073709551616
    else x % 18446744073709551616 - 18446744073709551616) = _
  split <;> omega

theorem ofInt64 {a : Int} (h : JLong a) : (Int64.ofInt a).toInt = a :=
  Int64.toInt_ofInt_of_le (by have := h.1; omega) (by have := h.2; omega)

theorem jlink_sint64_add : JSBin "add" fun x y => jSintSignExtend (jLAdd x y) 64 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.ofInt a + Int64.ofInt b).toInt) = _
  rw [Int64.toInt_add, ofInt64 ha, ofInt64 hb, bmod64_eq]; rfl

theorem jlink_sint64_sub : JSBin "sub" fun x y => jSintSignExtend (jLSub x y) 64 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.ofInt a - Int64.ofInt b).toInt) = _
  rw [Int64.toInt_sub, ofInt64 ha, ofInt64 hb, bmod64_eq]; rfl

theorem jlink_sint64_mul : JSBin "mul" fun x y => jSintSignExtend (jLMul x y) 64 := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.sint 64 ((Int64.ofInt a * Int64.ofInt b).toInt) = _
  rw [Int64.toInt_mul, ofInt64 ha, ofInt64 hb, bmod64_eq]; rfl

-- model: `==`, `<`, `<=` on `long` compare the numbers (JLS §15.20.1, §15.21.1).
def jLEq (a b : Int) : Bool := decide (a = b)

theorem jlink_sint64_eq : JSRel "eq" jLEq := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

theorem jlink_sint64_lt : JSRel "lt" jULtL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.bool (decide (Int64.ofInt a < Int64.ofInt b)) = _
  rw [jULtL.eq_1, decide_eq_decide.mpr (by rw [Int64.lt_iff_toInt_lt, ofInt64 ha, ofInt64 hb])]

theorem jlink_sint64_le : JSRel "le" jULeL := by
  rintro a b ha hb v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, sops] at h
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [sintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  show Val.bool (decide (Int64.ofInt a ≤ Int64.ofInt b)) = _
  rw [jULeL.eq_1, decide_eq_decide.mpr (by rw [Int64.le_iff_toInt_le, ofInt64 ha, ofInt64 hb])]

end Correctness.EndToEnd
