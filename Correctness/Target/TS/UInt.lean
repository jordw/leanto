import Correctness.Target.TS.KSim

/-!
# Link 3, TypeScript: unsigned fixed-width primitives (proofs-0.8)

A `uintN` value is a `bigint` in TypeScript, kept in `[0, 2^N)` by the checker (kind
`ubig N`). On operands in that range, the IR's `uint<N>_<op>` (Lean's `UIntN` operations,
`Leanto/IR/EvalPrim.lean`'s `uops`) is plain arithmetic modulo `2^N`, which is what the
printed TypeScript computes: `BigInt.asUintN(N, a + b)`, `rt.natDiv(a, b)`, `a < b`, …
This file proves the IR side of each operation of the subset (`uint_bin_sem`,
`uint_cmp_sem`, `uint_to_nat_sem`, `uint_of_nat_sem`) and the host side's arithmetic;
`Check.lean` puts them together.
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Check
open Correctness.Target.TS

/-! ## `UIntN` on operands in range -/

/-- What the operations of the subset compute, at a width the IR evaluates. -/
theorem uops_spec {w : Nat} (hw : widthOk w = true) : ∃ o, uops w = some o ∧
    (∀ a b, o.add a b = (a + b) % 2 ^ w) ∧ (∀ a b, o.mul a b = (a * b) % 2 ^ w) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.sub a b = (2 ^ w - b + a) % 2 ^ w) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.div a b = a / b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.mod a b = a % b) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.lt a b = decide (a < b)) ∧
    (∀ a b, a < 2 ^ w → b < 2 ^ w → o.le a b = decide (a ≤ b)) := by
  rcases widthOk_cases hw with rfl | rfl | rfl | rfl <;>
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [mkUOps,
      show ∀ x y : UInt8, x.add y = x + y from fun _ _ => rfl,
      show ∀ x y : UInt16, x.add y = x + y from fun _ _ => rfl,
      show ∀ x y : UInt32, x.add y = x + y from fun _ _ => rfl,
      show ∀ x y : UInt64, x.add y = x + y from fun _ _ => rfl,
      show ∀ x y : UInt8, x.sub y = x - y from fun _ _ => rfl,
      show ∀ x y : UInt16, x.sub y = x - y from fun _ _ => rfl,
      show ∀ x y : UInt32, x.sub y = x - y from fun _ _ => rfl,
      show ∀ x y : UInt64, x.sub y = x - y from fun _ _ => rfl,
      show ∀ x y : UInt8, x.mul y = x * y from fun _ _ => rfl,
      show ∀ x y : UInt16, x.mul y = x * y from fun _ _ => rfl,
      show ∀ x y : UInt32, x.mul y = x * y from fun _ _ => rfl,
      show ∀ x y : UInt64, x.mul y = x * y from fun _ _ => rfl,
      show ∀ x y : UInt8, x.div y = x / y from fun _ _ => rfl,
      show ∀ x y : UInt16, x.div y = x / y from fun _ _ => rfl,
      show ∀ x y : UInt32, x.div y = x / y from fun _ _ => rfl,
      show ∀ x y : UInt64, x.div y = x / y from fun _ _ => rfl,
      show ∀ x y : UInt8, x.mod y = x % y from fun _ _ => rfl,
      show ∀ x y : UInt16, x.mod y = x % y from fun _ _ => rfl,
      show ∀ x y : UInt32, x.mod y = x % y from fun _ _ => rfl,
      show ∀ x y : UInt64, x.mod y = x % y from fun _ _ => rfl,
      UInt8.toNat_add, UInt16.toNat_add, UInt32.toNat_add, UInt64.toNat_add,
      UInt8.toNat_sub, UInt16.toNat_sub, UInt32.toNat_sub, UInt64.toNat_sub,
      UInt8.toNat_mul, UInt16.toNat_mul, UInt32.toNat_mul, UInt64.toNat_mul,
      UInt8.toNat_div, UInt16.toNat_div, UInt32.toNat_div, UInt64.toNat_div,
      UInt8.toNat_mod, UInt16.toNat_mod, UInt32.toNat_mod, UInt64.toNat_mod,
      UInt8.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
      UInt8.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le,
      UInt8.toNat_ofNat', UInt16.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_ofNat'] <;>
    first
      | (simp only [Nat.mod_eq_of_lt (‹_ < 2 ^ _› : _ < 2 ^ _)]; done)
      | (rename_i ha hb; simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb])
      | simp [Nat.add_mod, Nat.mul_mod]

theorem uintOfNat_eq {w : Nat} (hw : widthOk w = true) (n : Nat) {p : Program} {s s' : EvalState}
    {v : Val} (h : runM (uintOfNat w n) p s = .ok (v, s')) : v = .uint w (n % 2 ^ w) ∧ s' = s := by
  rcases widthOk_cases hw with rfl | rfl | rfl | rfl <;> simp only [uintOfNat] at h <;>
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h <;>
    simp [UInt8.toNat_ofNat', UInt16.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_ofNat']

/-! ## Operands -/

/-- An operand as the IR's `uint` arm sees it (`literalsAs`): a number literal is read at
the width. -/
def litU (w : Nat) : Val → Val
  | .nat n => .uint w (n % 2 ^ w)
  | .int i => .uint w (Int.toNat (i % 2 ^ w))
  | v => v

theorem literalsAs_eq (w : Nat) {o : String} (ho : (o == "of_nat") = false) (vs : List Val) :
    evalPrimArms.literalsAs (fun n => .uint w (n % 2 ^ w)) (fun i => .uint w (Int.toNat (i % 2 ^ w)))
      o vs = vs.map (litU w) := by
  simp only [evalPrimArms.literalsAs, ho, Bool.false_eq_true, ↓reduceIte]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, ih]; cases v <;> rfl

/-- An operand of kind `ubig w` read by the IR's `uintOf`: its number is the host's. -/
theorem uintOf_litU {ty : Types} {w : Nat} {va : Val} {ta : TVal} (hk : RepK ty (.ubig w) va ta)
    {p : Program} {s s' : EvalState} {c n : Nat}
    (h : runM (uintOf (litU w va)) p s = .ok ((c, n), s')) : ta = .big n ∧ n < 2 ^ w ∧ s' = s := by
  obtain ⟨hrep, ⟨i, rfl, h0, h1⟩, -⟩ := hk
  cases va with
  | nat m =>
    cases hrep
    simp only [litU, uintOf] at h
    obtain ⟨hcn, rfl⟩ := runM_pure_ok' h
    have hm : m < 2 ^ w := by exact_mod_cast h1
    simp only [Prod.mk.injEq] at hcn
    obtain ⟨-, rfl⟩ := hcn
    rw [Nat.mod_eq_of_lt hm]
    exact ⟨rfl, hm, rfl⟩
  | int j =>
    cases hrep
    simp only [litU, uintOf] at h
    obtain ⟨hcn, rfl⟩ := runM_pure_ok' h
    simp only [Prod.mk.injEq] at hcn
    obtain ⟨-, rfl⟩ := hcn
    have hj := Int.emod_eq_of_lt h0 h1
    rw [hj]
    have h2 : ((2:Int) ^ w) = ((2 ^ w : Nat) : Int) := by simp
    rw [h2] at h1
    refine ⟨by rw [Int.toNat_of_nonneg h0], by omega, rfl⟩
  | uint b m =>
    cases hrep
    simp only [litU, uintOf] at h
    obtain ⟨hcn, rfl⟩ := runM_pure_ok' h
    simp only [Prod.mk.injEq] at hcn
    obtain ⟨-, rfl⟩ := hcn
    exact ⟨rfl, by exact_mod_cast h1, rfl⟩
  | _ => all_goals (simp only [litU, uintOf] at h; exact (runM_failWith_ne h).elim)

/-! ## The arms -/

section arms
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem arms_uint2 {w : Nat} {o : String} (ho : (o == "of_nat") = false) {a b : Val}
    (h : runM (evalPrimArms ap (.uint w o) [a, b]) p s = .ok (v, s')) :
    runM (evalPrimArms.uintPrim w o [litU w a, litU w b]) p s = .ok (v, s') := by
  unfold evalPrimArms at h; dsimp only at h
  rw [literalsAs_eq w ho] at h
  exact h

theorem arms_uint1 {w : Nat} {o : String} (ho : (o == "of_nat") = false) {a : Val}
    (h : runM (evalPrimArms ap (.uint w o) [a]) p s = .ok (v, s')) :
    runM (evalPrimArms.uintPrim w o [litU w a]) p s = .ok (v, s') := by
  unfold evalPrimArms at h; dsimp only at h
  rw [literalsAs_eq w ho] at h
  exact h

/-- A binary arm `return .uint w (f (← uintOf a).2 (← uintOf b).2)` on operands of kind `ubig w`. -/
theorem uint2_run {ty : Types} {w : Nat} {f : Nat → Nat → Nat} {a b : Val} {ta tb : TVal}
    (ha : RepK ty (.ubig w) a ta) (hb : RepK ty (.ubig w) b tb)
    (h : runM (do let x ← uintOf (litU w a); let y ← uintOf (litU w b); pure (Val.uint w (f x.2 y.2))
      : EvalM Val) p s = .ok (v, s')) :
    ∃ x y : Nat, ta = .big x ∧ tb = .big y ∧ x < 2 ^ w ∧ y < 2 ^ w ∧ v = .uint w (f x y) := by
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  obtain ⟨rfl, hx', -⟩ := uintOf_litU ha hx
  obtain ⟨rfl, hy', -⟩ := uintOf_litU hb hy
  exact ⟨x, y, rfl, rfl, hx', hy', rfl⟩

/-- The arithmetic of the subset: add, sub, mul, div, mod. -/
theorem uint_arith_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {o : String} {a b : Val}
    {ta tb : TVal} (ha : RepK ty (.ubig w) a ta) (hb : RepK ty (.ubig w) b tb)
    (ho : o = "add" ∨ o = "sub" ∨ o = "mul" ∨ o = "div" ∨ o = "mod")
    (h : runM (evalPrimArms ap (.uint w o) [a, b]) p s = .ok (v, s')) :
    ∃ x y : Nat, ta = .big x ∧ tb = .big y ∧ x < 2 ^ w ∧ y < 2 ^ w ∧
      ((o = "add" ∧ v = .uint w ((x + y) % 2 ^ w)) ∨ (o = "sub" ∧ v = .uint w ((2 ^ w - y + x) % 2 ^ w)) ∨
       (o = "mul" ∧ v = .uint w ((x * y) % 2 ^ w)) ∨ (o = "div" ∧ v = .uint w (x / y)) ∨
       (o = "mod" ∧ v = .uint w (x % y))) := by
  have ho' : (o == "of_nat") = false := by rcases ho with rfl | rfl | rfl | rfl | rfl <;> rfl
  have h2 := arms_uint2 ho' h
  obtain ⟨u, hu, hadd, hmul, hsub, hdiv, hmod, -, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x, y, rfl, rfl, hx, hy, rfl⟩ := uint2_run ha hb h2
    exact ⟨x, y, rfl, rfl, hx, hy, Or.inl ⟨rfl, by rw [hadd]⟩⟩
  · obtain ⟨x, y, rfl, rfl, hx, hy, rfl⟩ := uint2_run ha hb h2
    exact ⟨x, y, rfl, rfl, hx, hy, Or.inr (Or.inl ⟨rfl, by rw [hsub x y hx hy]⟩)⟩
  · obtain ⟨x, y, rfl, rfl, hx, hy, rfl⟩ := uint2_run ha hb h2
    exact ⟨x, y, rfl, rfl, hx, hy, Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hmul]⟩))⟩
  · obtain ⟨x, y, rfl, rfl, hx, hy, rfl⟩ := uint2_run ha hb h2
    exact ⟨x, y, rfl, rfl, hx, hy, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hdiv x y hx hy]⟩)))⟩
  · obtain ⟨x, y, rfl, rfl, hx, hy, rfl⟩ := uint2_run ha hb h2
    exact ⟨x, y, rfl, rfl, hx, hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hmod x y hx hy]⟩)))⟩

/-- The comparisons of the subset: eq, lt, le. -/
theorem uint_cmp_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {o : String} {a b : Val}
    {ta tb : TVal} (ha : RepK ty (.ubig w) a ta) (hb : RepK ty (.ubig w) b tb)
    (ho : o = "eq" ∨ o = "lt" ∨ o = "le")
    (h : runM (evalPrimArms ap (.uint w o) [a, b]) p s = .ok (v, s')) :
    ∃ x y : Nat, ta = .big x ∧ tb = .big y ∧
      ((o = "eq" ∧ v = .bool (decide (x = y))) ∨ (o = "lt" ∧ v = .bool (decide (x < y))) ∨
       (o = "le" ∧ v = .bool (decide (x ≤ y)))) := by
  have ho' : (o == "of_nat") = false := by rcases ho with rfl | rfl | rfl <;> rfl
  have h2 := arms_uint2 ho' h
  obtain ⟨u, hu, -, -, -, -, -, hlt, hle⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h2
  rcases ho with rfl | rfl | rfl
  · obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
    obtain ⟨rfl, -, -⟩ := uintOf_litU ha hx
    obtain ⟨rfl, -, -⟩ := uintOf_litU hb hy
    exact ⟨x, y, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
    obtain ⟨rfl, hx', -⟩ := uintOf_litU ha hx
    obtain ⟨rfl, hy', -⟩ := uintOf_litU hb hy
    exact ⟨x, y, rfl, rfl, Or.inr (Or.inl ⟨rfl, by rw [hlt x y hx' hy']⟩)⟩
  · obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h2
    obtain ⟨rfl, hx', -⟩ := uintOf_litU ha hx
    obtain ⟨rfl, hy', -⟩ := uintOf_litU hb hy
    exact ⟨x, y, rfl, rfl, Or.inr (Or.inr ⟨rfl, by rw [hle x y hx' hy']⟩)⟩

theorem uint_to_nat_sem {ty : Types} {w : Nat} {a : Val} {ta : TVal} (ha : RepK ty (.ubig w) a ta)
    (h : runM (evalPrimArms ap (.uint w "to_nat") [a]) p s = .ok (v, s')) :
    ∃ x : Nat, ta = .big x ∧ x < 2 ^ w ∧ v = .nat x := by
  have h2 := arms_uint1 (o := "to_nat") rfl h
  cases hu : uops w with
  | none =>
    simp only [evalPrimArms.uintPrim, hu] at h2
    exact (runM_throw_ne h2).elim
  | some u =>
    simp only [evalPrimArms.uintPrim, hu] at h2
    obtain ⟨⟨c, x⟩, s1, hx, rfl, -⟩ := un_arm h2
    obtain ⟨rfl, hx', -⟩ := uintOf_litU ha hx
    exact ⟨x, rfl, hx', rfl⟩

theorem uint_of_nat_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {a : Val} {ta : TVal}
    (ha : Rep ty a ta) (h : runM (evalPrimArms ap (.uint w "of_nat") [a]) p s = .ok (v, s')) :
    ∃ x : Nat, ta = .big x ∧ v = .uint w (x % 2 ^ w) := by
  unfold evalPrimArms at h; dsimp only at h
  simp only [evalPrimArms.literalsAs] at h
  obtain ⟨u, hu, -⟩ := uops_spec hw
  simp only [evalPrimArms.uintPrim, hu] at h
  obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, -⟩ := uintOfNat_eq hw x h2
  cases ha
  exact ⟨x, rfl, rfl⟩
end arms

/-! ## The host side -/

theorem asUintN_nat (w x : Nat) :
    gcallOf "BigInt.asUintN" [.num w, .big (x : Int)] = some (.big ((x % 2 ^ w : Nat) : Int)) := by
  simp [gcallOf, Int.natCast_emod]

theorem asUintN_sub (w x y : Nat) (hy : y < 2 ^ w) :
    gcallOf "BigInt.asUintN" [.num w, .big ((x : Int) - y)] =
      some (.big ((2 ^ w - y + x) % 2 ^ w : Nat)) := by
  simp only [gcallOf, Option.some.injEq, TVal.big.injEq]
  have : (2:Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  rw [Int.natCast_emod, this]
  generalize hM : 2 ^ w = M at *
  have e : ((M - y + x : Nat) : Int) = ((x : Int) - y) + (M : Int) * 1 := by omega
  rw [e, Int.add_mul_emod_self_left]

theorem RepK.uint {ty : Types} {w r : Nat} (hr : r < 2 ^ w) :
    RepK ty (.ubig w) (.uint w r) (.big r) :=
  ⟨Rep.uint w r, ⟨r, rfl, by omega, by exact_mod_cast hr⟩, trivial⟩

end Correctness.Target.TS.K
