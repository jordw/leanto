import Correctness.EndToEnd.RubyArrays
import Correctness.EndToEnd.JavaUBits

/-!
# Ruby links: `UInt8`..`UInt64` (`add`, `sub`, `mul`, `div`, `mod`, `and`, `or`, `xor`,
`shl`, `shr`, `not`, `eq`, `lt`, `le`, `to_nat`, `of_nat`, at every width)

A value of `UIntN` is the nonnegative `Integer` below `2^N` (RubyModels.lean). The
backend's templates (`bUint`, quoted with their models `rb_u_*` in
Correctness/Runtime/Ruby.lean) compute on `Integer`s and mask with `& (2^N - 1)` where
the result can leave the range; `to_nat` passes the value through. The IR evaluator
computes in Lean's `UIntN` (`uops`); `uops_spec` and `juops_bits` (the Rust and Java
links) say what each of those operations is on the numbers, and each link below closes
the gap to the Ruby model by arithmetic.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval Correctness.EndToEnd.UInt
open Correctness.Runtime.Ruby

/-- A binary `UIntN` primitive is the template `f` on the `Integer`s (operands in range). -/
def RUBin (w : Nat) (op : String) (f : Int → Int → Int) : Prop :=
  wOk w → ∀ (a b : Nat), a < 2 ^ w → b < 2 ^ w → ∀ v, RRan (.uint w op) [.uint w a, .uint w b] v →
    ∃ r : Nat, v = .uint w r ∧ (r : Int) = f a b

/-- A `UIntN` comparison is the operator `f` on the `Integer`s. -/
def RURel (w : Nat) (op : String) (f : Int → Int → Bool) : Prop :=
  wOk w → ∀ (a b : Nat), a < 2 ^ w → b < 2 ^ w → ∀ v, RRan (.uint w op) [.uint w a, .uint w b] v →
    v = .bool (f a b)

def RUNot (w : Nat) : Prop :=
  wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ v, RRan (.uint w "not") [.uint w a] v →
    ∃ r : Nat, v = .uint w r ∧ (r : Int) = rb_u_not w a

/-- `to_nat` prints its operand: the `Integer` is the number. -/
def RUToNat (w : Nat) : Prop :=
  wOk w → ∀ (a : Nat), a < 2 ^ w → ∀ v, RRan (.uint w "to_nat") [.uint w a] v → v = .nat a

def RUOfNat (w : Nat) : Prop :=
  wOk w → ∀ (n : Nat) v, RRan (.uint w "of_nat") [.nat n] v →
    ∃ r : Nat, v = .uint w r ∧ (r : Int) = rb_u_of_nat w n

/-- The IR's run of a binary `uint` arm, once `uops` is unfolded. -/
theorem urun_bin {w a b : Nat} {f : Nat → Nat → Nat}
    {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (do let x ← uintOf (.uint w a); let y ← uintOf (.uint w b); pure (Val.uint w (f x.2 y.2)) : EvalM Val) p s
      = .ok (v, s')) : v = .uint w (f a b) := by
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

theorem urun_rel {w a b : Nat} {f : Nat → Nat → Bool}
    {p : Program} {s s' : EvalState} {v : Val}
    (h : runM (do let x ← uintOf (.uint w a); let y ← uintOf (.uint w b); pure (Val.bool (f x.2 y.2)) : EvalM Val) p s
      = .ok (v, s')) : v = .bool (f a b) := by
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  simp only [uintOf] at hx hy
  obtain ⟨hx', -⟩ := runM_pure_ok' hx
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hx'; cases hy'
  rfl

theorem pow_cast (w : Nat) : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by push_cast; rfl

/-! ## The links -/

theorem rlink_uint_add (w : Nat) : RUBin w "add" (rb_u_add w) := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "add") rfl h
  obtain ⟨u, hu, hadd, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hadd, rb_u_add, rb_mask, pow_cast, Int.natCast_emod]; rfl

theorem rlink_uint_mul (w : Nat) : RUBin w "mul" (rb_u_mul w) := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "mul") rfl h
  obtain ⟨u, hu, -, hmul, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hmul, rb_u_mul, rb_mask, pow_cast, Int.natCast_emod]; rfl

theorem rlink_uint_sub (w : Nat) : RUBin w "sub" (rb_u_sub w) := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "sub") rfl h
  obtain ⟨u, hu, -, -, hsub, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hsub a b ha hb, rb_u_sub, rb_mask, pow_cast, Int.natCast_emod]
  generalize 2 ^ w = P at hb ⊢
  have hc : (((P - b + a) : Nat) : Int) = ((a : Int) - b) + (P : Int) * 1 := by omega
  rw [hc, Int.add_mul_emod_self_left]

theorem rlink_uint_div (w : Nat) : RUBin w "div" rb_u_div := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "div") rfl h
  obtain ⟨u, hu, -, -, -, hdiv, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hdiv a b ha hb, rb_u_div, rb_nat_div_eq]

theorem rlink_uint_mod (w : Nat) : RUBin w "mod" rb_u_mod := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "mod") rfl h
  obtain ⟨u, hu, -, -, -, -, hmod, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hmod a b ha hb, rb_u_mod, rb_nat_mod_eq]

theorem rlink_uint_and (w : Nat) : RUBin w "and" rb_u_and := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "and") rfl h
  obtain ⟨u, hu, hand, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hand a b ha hb, rb_u_and, HostRbAndNat, Int.toNat_natCast, Int.toNat_natCast]

theorem rlink_uint_or (w : Nat) : RUBin w "or" rb_u_or := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "or") rfl h
  obtain ⟨u, hu, -, hor, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hor a b ha hb, rb_u_or, HostRbOrNat, Int.toNat_natCast, Int.toNat_natCast]

theorem rlink_uint_xor (w : Nat) : RUBin w "xor" rb_u_xor := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "xor") rfl h
  obtain ⟨u, hu, -, -, hxor, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hxor a b ha hb, rb_u_xor, HostRbXorNat, Int.toNat_natCast, Int.toNat_natCast]

theorem rlink_uint_shl (w : Nat) : RUBin w "shl" (rb_u_shl w) := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "shl") rfl h
  obtain ⟨u, hu, -, -, -, hshl, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hshl a b ha hb, rb_u_shl, rb_uint_amt_eq, rb_mask, HostRbShl, Nat.shiftLeft_eq, pow_cast,
    Int.natCast_emod]
  push_cast; rfl

theorem rlink_uint_shr (w : Nat) : RUBin w "shr" (rb_u_shr w) := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "shr") rfl h
  obtain ⟨u, hu, -, -, -, -, hshr, -⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  refine ⟨_, urun_bin h2, ?_⟩
  rw [hshr a b ha hb, rb_u_shr, rb_uint_amt_eq, HostRbShr, HostRbFloorDiv, Nat.shiftRight_eq_div_pow]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt (Int.pow_pos (by decide)))]
  push_cast; rfl

theorem rlink_uint_not (w : Nat) : RUNot w := by
  rintro hw a ha v ⟨ap, p, s, s', h⟩
  have h2 := uint_un_run (op := "not") rfl h
  obtain ⟨u, hu, -, -, -, -, -, hcpl⟩ := juops_bits hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  refine ⟨_, hv, ?_⟩
  rw [hcpl a ha, rb_u_not, rb_mask, HostRbNot, pow_cast]
  have hpos := Nat.two_pow_pos w
  generalize 2 ^ w = P at ha hpos ⊢
  have hz : -(a : Int) - 1 = ((P - 1 - a : Nat) : Int) + (P : Int) * (-1) := by omega
  rw [hz, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem rlink_uint_eq (w : Nat) : RURel w "eq" rbEq := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "eq") rfl h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  rw [urun_rel (f := fun x y => decide (x = y)) h2, rbEq]
  congr 1; exact decide_eq_decide.mpr (by omega)

theorem rlink_uint_lt (w : Nat) : RURel w "lt" rbLt := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "lt") rfl h
  obtain ⟨u, hu, -, -, -, -, -, hlt, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  rw [urun_rel h2, hlt a b ha hb, rbLt]
  congr 1; exact decide_eq_decide.mpr (by omega)

theorem rlink_uint_le (w : Nat) : RURel w "le" rbLe := by
  rintro hw a b ha hb v ⟨ap, p, s, s', h⟩
  have h2 := uint_bin_run (op := "le") rfl h
  obtain ⟨u, hu, -, -, -, -, -, -, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  rw [urun_rel h2, hle a b ha hb, rbLe]
  congr 1; exact decide_eq_decide.mpr (by omega)

theorem rlink_uint_to_nat (w : Nat) : RUToNat w := by
  rintro hw a ha v ⟨ap, p, s, s', h⟩
  have h2 := uint_un_run (op := "to_nat") rfl h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  obtain ⟨⟨c, y⟩, s1, hy, hv, -⟩ := un_arm h2
  simp only [uintOf] at hy
  obtain ⟨hy', -⟩ := runM_pure_ok' hy
  cases hy'
  exact hv

theorem rlink_uint_of_nat (w : Nat) : RUOfNat w := by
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
  rw [rb_u_of_nat, rb_mask, pow_cast, Int.natCast_emod]

end Correctness.EndToEnd
