import Correctness.EndToEnd.JavaUBitsSpec

/-!
# Java's `UIntN` bitwise primitives: the `long` templates (link 4)

The printer's templates (`Leanto/Backend/Java.lean`, `uintPrim`): `a & b`, `a | b`,
`a ^ b` at every width (operands in range, so no mask); `~a & mask` below 64 bits
and `~a` at 64; `(a << c) & mask` below 64 bits and `a << c` at 64; `a >>> c`;
the count `c` is `(b % w)` below 64 bits and `b` at 64 (Java's `long` shifts take
the count modulo 64). A literal count `k` is printed as the number `k % w`, the
value the template computes from it (a fact the builder knows, as `known`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.EndToEnd.UInt
open Correctness.Runtime.HostJava (jlong)

attribute [local irreducible] jlong

/-- The 64-bit pattern of a `long` value, as an unsigned number. -/
def jPattern (x : Int) : Nat := (x % 18446744073709551616).toNat

-- model: `&`, `|`, `^` on `long` act bit by bit on the 64-bit two's-complement patterns
-- (JLS §15.22.1, §4.2); `~x` is `(-x) - 1` (JLS §15.15.5).
def jLAnd (x y : Int) : Int := jlong ((jPattern x &&& jPattern y : Nat) : Int)
def jLOr (x y : Int) : Int := jlong ((jPattern x ||| jPattern y : Nat) : Int)
def jLXor (x y : Int) : Int := jlong ((jPattern x ^^^ jPattern y : Nat) : Int)
def jLNot (x : Int) : Int := jlong (-x - 1)

-- model: `x << n` on `long` multiplies by `2^(n mod 64)` and wraps, and `x >>> n` shifts the
-- 64-bit pattern right by `n mod 64`, filling with zeros (JLS §15.19: only the low six
-- bits of the count are used); `%` on `long` is the remainder whose sign is the
-- dividend's (JLS §15.17.3).
def jLShl (x n : Int) : Int := jlong (x * 2 ^ (n % 64).toNat)
def jLUShr (x n : Int) : Int := jlong ((jPattern x >>> (n % 64).toNat : Nat) : Int)
def jLRem (x y : Int) : Int := x.tmod y

/-- The shift count the template computes: `(b % w)` below 64 bits, `b` at 64. -/
def jUCount (w : Nat) (y : Int) : Int := if w = 64 then y else jLRem y w

/-! ### Facts -/

theorem jPattern_jlong {a : Nat} (ha : (a : Int) < 18446744073709551616) : jPattern (jlong a) = a := by
  unfold jPattern
  rw [jlong_emod]
  omega

/-- The count the template computes, modulo 64, is the IR's count `b % w`. -/
theorem jUCount_mod {w : Nat} (hw : wOk w) {b : Nat} (hb : b < 2 ^ w) :
    (jUCount w (jlong b) % 64).toNat = b % w := by
  unfold jUCount
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · subst h64
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), jlong_emod_dvd (by decide)]
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hb32 : (b : Int) < 4294967296 := by
      have : b < 4294967296 := Nat.lt_of_lt_of_le hb hs
      omega
    rw [jlong_nat (by omega), jLRem, Int.tmod_eq_emod_of_nonneg (by omega)]
    have hw64 : w < 64 := by rcases wOk_cases hw with rfl | rfl | rfl | rfl <;> simp_all
    have hwpos : 0 < w := by rcases wOk_cases hw with rfl | rfl | rfl | rfl <;> decide
    have : (b : Int) % (w : Int) < 64 := by
      have := Int.emod_lt_of_pos (b : Int) (by omega : (0 : Int) < w); omega
    rw [Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) this]
    omega

/-- The IR's run of a one-operand `uint` primitive, on an operand in range. -/
theorem uint_un_run {w : Nat} {op : String} (ho : (op == "of_nat") = false) {a : Nat} {v : Val}
    {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState}
    (h : runM (evalPrim ap (.uint w op) [.uint w a]) p s = .ok (v, s')) :
    runM (evalPrimArms.uintPrim w op [.uint w a]) p s = .ok (v, s') :=
  arms_uint1 ho (evalPrim_ok _ _ _ _ _ _ _ h)

/-! ### The links -/

theorem jlink_uint_and (w : Nat) : JUBin "and" w jLAnd := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "and") rfl h
  obtain ⟨u, hu, hand, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hand a b ha hb, jLAnd, jPattern_jlong (lt64 hw ha), jPattern_jlong (lt64 hw hb)]

theorem jlink_uint_or (w : Nat) : JUBin "or" w jLOr := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "or") rfl h
  obtain ⟨u, hu, -, hor, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hor a b ha hb, jLOr, jPattern_jlong (lt64 hw ha), jPattern_jlong (lt64 hw hb)]

theorem jlink_uint_xor (w : Nat) : JUBin "xor" w jLXor := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "xor") rfl h
  obtain ⟨u, hu, -, -, hxor, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hxor a b ha hb, jLXor, jPattern_jlong (lt64 hw ha), jPattern_jlong (lt64 hw hb)]

theorem jlink_uint_shl (w : Nat) : JUBin "shl" w fun x y => jUWrap w (jLShl x (jUCount w y)) := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "shl") rfl h
  obtain ⟨u, hu, -, -, -, hshl, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hshl a b ha hb, jLShl, jUCount_mod hw hb]
  refine wrap_tmpl hw _ _ ?_
  have hd := wOk_dvd hw
  generalize 2 ^ w = P at hd ⊢
  rw [Int.mul_emod, jlong_emod_dvd hd, ← Int.mul_emod, Nat.shiftLeft_eq, Int.natCast_emod]
  push_cast; rfl

theorem jlink_uint_shr (w : Nat) : JUBin "shr" w fun x y => jLUShr x (jUCount w y) := by
  simp only [JUBin]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "shr") rfl h
  obtain ⟨u, hu, -, -, -, -, hshr, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hshr a b ha hb, jLUShr, jUCount_mod hw hb, jPattern_jlong (lt64 hw ha)]

theorem jlink_uint_not (w : Nat) : wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ v, URan (.uint w "not") [.uint w a] v →
    ∃ r, v = .uint w r ∧ jlong r = jUWrap w (jLNot (jlong a)) := by
  rintro hw a ha v ⟨ap, p, s, s', h⟩
  have h2 := uint_un_run (op := "not") rfl h
  obtain ⟨u, hu, -, -, -, -, -, hcpl⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  refine ⟨_, hv, ?_⟩
  rw [hcpl a ha, jLNot]
  refine wrap_tmpl hw _ _ ?_
  have hd := wOk_dvd hw
  have hpos := Nat.two_pow_pos w
  generalize 2 ^ w = P at hd ha hpos ⊢
  have hj := jlong_emod_dvd hd (a : Int)
  obtain ⟨m, hm⟩ : (P : Int) ∣ (jlong (a : Int) - a) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hj, Int.sub_self, Int.zero_emod])
  have hz : -(jlong (a : Int)) - 1 = ((P - 1 - a : Nat) : Int) + (P : Int) * (-1 - m) := by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega
  rw [hz, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

end Correctness.EndToEnd
