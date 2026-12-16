import Correctness.Runtime.Java
import Correctness.EndToEnd.RustUInt

/-!
# Java's `UInt8`..`UInt64` primitives: the `long` templates return what `evalPrim` returns (link 4)

Part of Correctness/EndToEnd/JavaPrims.lean's table, in a module of its own.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.EndToEnd.UInt
open Correctness.Runtime.HostJava (jlong unsignedOf)

-- `jlong` and `unsignedOf` are opened only by name: a definitional check that unfolds them
-- (`rfl` after `rw` or `unfold`) reduces `Nat.add` against `2^63` one step at a time.
attribute [local irreducible] jlong unsignedOf

/-- The arguments the IR accepts, and the run that returned. -/
abbrev URan (op : Prim) (args : List Val) (v : Val) : Prop :=
  ∃ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState),
    runM (evalPrim ap op args) p s = .ok (v, s')

-- model: `<`, `<=` on `long` compare the numbers (JLS §15.20.1).
def jULtL (a b : Int) : Bool := decide (a < b)
def jULeL (a b : Int) : Bool := decide (a ≤ b)

-- model: `BigInteger.valueOf(long)` is the `BigInteger` of that value (javadoc).
def jUValueOf (a : Int) : Int := a

/-! ### `UInt8`..`UInt64` on `long`

A `UIntN` value `n` is the `long` `jlong n`: `n` itself below 64 bits, the bit pattern
for `UInt64` (Correctness/Runtime/HostJava.lean, J1). The printer's templates
(`Leanto/Backend/Java.lean`, `uintPrim`): `+ - *` on `long`, then `& mask` below 64
bits; `==`; `<`, `<=` below 64 bits and `Long.compareUnsigned(a, b) < 0`, `<= 0` at 64;
`Rt.uintDiv`, `uintMod`, `uint64Div`, `uint64Mod` (Correctness/Runtime/Java.lean);
`BigInteger.valueOf(a)` below 64 bits and `Rt.uint64ToNat(a)` at 64 for `to_nat`. -/

-- model: `+`, `-`, `*` on `long` wrap modulo 2^64 (JLS §15.18.2, §15.17.1; J1).
def jLAdd (x y : Int) : Int := jlong (x + y)
def jLSub (x y : Int) : Int := jlong (x - y)
def jLMul (x y : Int) : Int := jlong (x * y)

-- model: `x & m` on `long`, `m` the printed mask `2^w - 1` (`0xFF…L`), keeps the low
-- `w` bits of the two's-complement `x`: `x mod 2^w` (JLS §15.22.1, §4.2).
def jMask (w : Nat) (x : Int) : Int := x % ((2 ^ w : Nat) : Int)

-- model: `Long.compareUnsigned(x, y)` compares the unsigned values of `x` and `y`:
-- negative, zero, positive (javadoc; J6 `unsignedOf`).
def jCmpU (x y : Int) : Int :=
  if unsignedOf x < unsignedOf y then -1 else if unsignedOf x = unsignedOf y then 0 else 1

/-- A template at width `w`: wrapped, then masked below 64 bits. -/
def jUWrap (w : Nat) (x : Int) : Int := if w = 64 then x else jMask w x

def jULt (w : Nat) (x y : Int) : Bool := if w = 64 then jULtL (jCmpU x y) 0 else jULtL x y
def jULe (w : Nat) (x y : Int) : Bool := if w = 64 then jULeL (jCmpU x y) 0 else jULeL x y
def jUDiv (w : Nat) (x y : Int) : Int :=
  if w = 64 then Correctness.Runtime.Java.uint64Div x y else Correctness.Runtime.Java.uintDiv x y
def jUMod (w : Nat) (x y : Int) : Int :=
  if w = 64 then Correctness.Runtime.Java.uint64Mod x y else Correctness.Runtime.Java.uintMod x y
def jUToNat (w : Nat) (x : Int) : Int :=
  if w = 64 then Correctness.Runtime.Java.uint64ToNat x else jUValueOf x

/-- A binary `UIntN` primitive is the template `f` on the `long`s (operands in range). -/
def JUBin (op : String) (w : Nat) (f : Int → Int → Int) : Prop :=
  wOk w → ∀ (a b : Nat), a < 2 ^ w → b < 2 ^ w → ∀ v, URan (.uint w op) [.uint w a, .uint w b] v →
    ∃ r, v = .uint w r ∧ jlong r = f (jlong a) (jlong b)

/-- A `UIntN` comparison is the template `f` on the `long`s. -/
def JURel (op : String) (w : Nat) (f : Int → Int → Bool) : Prop :=
  wOk w → ∀ (a b : Nat), a < 2 ^ w → b < 2 ^ w → ∀ v, URan (.uint w op) [.uint w a, .uint w b] v →
    v = .bool (f (jlong a) (jlong b))

/-! ### Width facts and `long` arithmetic, once for every width -/

/-- The widths, split at 64 bits. (`2 ^ w` is kept abstract: the cast of `2 ^ 64` to `Int`
sends `simp` and `norm_cast` into unbounded recursion.) -/
theorem wOk_split {w : Nat} (hw : wOk w) :
    (w = 64 ∧ 2 ^ w = 18446744073709551616) ∨ (w ≠ 64 ∧ 2 ^ w ≤ 4294967296) := by
  rcases wOk_cases hw with rfl | rfl | rfl | rfl
  · exact .inr ⟨by decide, by decide⟩
  · exact .inr ⟨by decide, by decide⟩
  · exact .inr ⟨by decide, by decide⟩
  · exact .inl ⟨rfl, by decide⟩

theorem wOk_le64 {w : Nat} (hw : wOk w) : 2 ^ w ≤ 18446744073709551616 := by
  rcases wOk_split hw with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

theorem wOk_dvd {w : Nat} (hw : wOk w) : ((2 ^ w : Nat) : Int) ∣ 18446744073709551616 := by
  have : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by rcases wOk_cases hw with rfl | rfl | rfl | rfl <;> decide)
  exact Int.natCast_dvd_natCast.mpr this

theorem jlong_nat {n : Nat} (h : n < 9223372036854775808) : jlong (n : Int) = n := by
  unfold jlong; omega

theorem jlong_emod (x : Int) : jlong x % 18446744073709551616 = x % 18446744073709551616 := by
  unfold jlong; omega

theorem jlong_congr {x y : Int} (h : x % 18446744073709551616 = y % 18446744073709551616) :
    jlong x = jlong y := by
  unfold jlong; omega

theorem jlong_inj {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (h : jlong (a : Int) = jlong (b : Int)) : a = b := by
  have h1 := Correctness.Runtime.Java.unsignedOf_jlong (a : Int) (by omega) (by omega)
  have h2 := Correctness.Runtime.Java.unsignedOf_jlong (b : Int) (by omega) (by omega)
  rw [h] at h1; omega

/-- Below 64 bits, the mask keeps what the exact value keeps: `jlong` only adds multiples of
`2^64`, which `2^w` divides. -/
theorem jlong_emod_dvd {P : Int} (hP : P ∣ 18446744073709551616) (x : Int) : jlong x % P = x % P := by
  obtain ⟨k, hk⟩ := hP
  have hj : jlong x = x - 18446744073709551616 * ((x + 9223372036854775808) / 18446744073709551616) := by
    unfold jlong; have := Int.emod_def (x + 9223372036854775808) 18446744073709551616; omega
  rw [hj, hk, Int.sub_emod, Int.mul_assoc, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]

/-- The masked template, below 64 bits, on the result's exact value `z`. -/
theorem mask_small {w : Nat} (hw : wOk w) (hs : 2 ^ w ≤ 4294967296) (z : Int) (r : Nat) (hr : (r : Int) = z % ((2 ^ w : Nat) : Int)) :
    jlong (r : Int) = jMask w (jlong z) := by
  unfold jMask
  rw [jlong_emod_dvd (wOk_dvd hw), ← hr]
  have h64 := wOk_le64 hw
  have hpos := Nat.two_pow_pos w
  generalize 2 ^ w = P at hr h64 hpos hs
  have h0 : (0 : Int) < (P : Int) := by omega
  have := Int.emod_lt_of_pos z h0
  exact jlong_nat (by omega)

theorem jlong_idem (x : Int) : jlong (jlong x) = jlong x := by
  unfold jlong; omega

/-- The wrapped template at 64 bits, on the result's exact value `z`. -/
theorem wrap64 (z : Int) (r : Nat) (hr : (r : Int) = z % 18446744073709551616) : jlong (r : Int) = jlong z := by
  apply jlong_congr; rw [← hr]; omega

/-- The IR's run of a binary `uint` primitive, on operands in range. -/
theorem uint_bin_run {w : Nat} {op : String} (ho : (op == "of_nat") = false) {a b : Nat} {v : Val}
    {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState}
    (h : runM (evalPrim ap (.uint w op) [.uint w a, .uint w b]) p s = .ok (v, s')) :
    runM (evalPrimArms.uintPrim w op [.uint w a, .uint w b]) p s = .ok (v, s') :=
  arms_uint2 ho (evalPrim_ok _ _ _ _ _ _ _ h)

/-- An operand in range is below `2^64`. -/
theorem lt64 {w : Nat} (hw : wOk w) {a : Nat} (ha : a < 2 ^ w) : (a : Int) < 18446744073709551616 := by
  have := wOk_le64 hw
  generalize 2 ^ w = P at ha this
  omega

theorem jlong_zero : jlong (0 : Int) = 0 := jlong_nat (n := 0) (by decide)

/-- The template at width `w` returns the `long` of `r`, from `r = z mod 2^w`. -/
theorem wrap_tmpl {w : Nat} (hw : wOk w) (z : Int) (r : Nat) (hr : (r : Int) = z % ((2 ^ w : Nat) : Int)) :
    jlong (r : Int) = jUWrap w (jlong z) := by
  unfold jUWrap
  rcases wOk_split hw with ⟨h64, hP⟩ | ⟨hne, hs⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h64)]
    apply jlong_congr
    rw [hr, hP]; exact Int.emod_emod _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact mask_small hw hs z r hr

/-! ### The links: `+`, `-`, `*` -/

theorem jlink_uint_add (w : Nat) : JUBin "add" w fun x y => jUWrap w (jLAdd x y) := by
  simp only [JUBin, JURel]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "add") rfl h
  obtain ⟨u, hu, hadd, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hadd]; unfold jLAdd
  refine wrap_tmpl hw _ _ ?_
  have hd := wOk_dvd hw
  generalize 2 ^ w = P at hd ⊢
  rw [Int.add_emod, jlong_emod_dvd hd, jlong_emod_dvd hd, ← Int.add_emod, Int.natCast_emod]
  rfl

theorem jlink_uint_sub (w : Nat) : JUBin "sub" w fun x y => jUWrap w (jLSub x y) := by
  simp only [JUBin, JURel]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "sub") rfl h
  obtain ⟨u, hu, -, -, hsub, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hsub a b ha hb]; unfold jLSub
  refine wrap_tmpl hw _ _ ?_
  have hd := wOk_dvd hw
  generalize 2 ^ w = P at hd hb ⊢
  rw [Int.sub_emod, jlong_emod_dvd hd, jlong_emod_dvd hd, ← Int.sub_emod, Int.natCast_emod]
  have hc : (((P - b + a) : Nat) : Int) = ((a : Int) - b) + (P : Int) * 1 := by omega
  rw [hc, Int.add_mul_emod_self_left]

theorem jlink_uint_mul (w : Nat) : JUBin "mul" w fun x y => jUWrap w (jLMul x y) := by
  simp only [JUBin, JURel]
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "mul") rfl h
  obtain ⟨u, hu, -, hmul, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu, litU] at h2
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  refine ⟨_, rfl, ?_⟩
  rw [hmul]; unfold jLMul
  refine wrap_tmpl hw _ _ ?_
  have hd := wOk_dvd hw
  generalize 2 ^ w = P at hd ⊢
  rw [Int.mul_emod, jlong_emod_dvd hd, jlong_emod_dvd hd, ← Int.mul_emod, Int.natCast_emod]
  rfl

end Correctness.EndToEnd
