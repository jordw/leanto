import Correctness.Target.TS.KSim
import Correctness.Runtime.IntN

/-!
# Link 3, TypeScript: signed fixed-width primitives (proofs-0.8)

An `intN` value is a `bigint` in TypeScript, kept in `[-2^(N-1), 2^(N-1))` by the checker
(kind `sbig N`). On operands in that range the IR's `sint<N>_<op>` (Lean's `IntN`
operations, `Leanto/IR/EvalPrim.lean`'s `sops`) is what the printed TypeScript computes:
`BigInt.asIntN(N, a op b)`, `BigInt.asIntN(N, rt.sintDiv(a, b))`, `rt.sintToNat(a)`, …
(`Correctness/Runtime/IntN.lean` proves the runtime's `sintDiv`/`sintMod` against
`IntN`). This file proves the IR side of each operation of the subset; `Check.lean` puts
them together.
-/

namespace Correctness.Target.TS.K

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Check
open Correctness.Target.TS
open Correctness.Runtime.HostTS Correctness.Runtime.IntN

/-- `x` is in the range of the signed width `w`. -/
def InR (w : Nat) (x : Int) : Prop := -(2 : Int) ^ (w - 1) ≤ x ∧ x < 2 ^ (w - 1)

/-! ## `IntN` on operands in range -/

theorem sops8_spec : ∃ o, sops 8 = some o ∧ (∀ x, o.ofInt x = asIntN 8 x) ∧
    ∀ a b, InR 8 a → InR 8 b →
      o.add a b = asIntN 8 (a + b) ∧ o.sub a b = asIntN 8 (a - b) ∧
      o.mul a b = asIntN 8 (a * b) ∧
      o.div a b = asIntN 8 (Correctness.Runtime.TS.sintDiv a b) ∧
      o.mod a b = asIntN 8 (Correctness.Runtime.TS.sintMod a b) ∧
      o.lt a b = decide (a < b) ∧ o.le a b = decide (a ≤ b) ∧ o.toNatClamp a = a.toNat := by
  have hof : ∀ x, (Int8.ofInt x).toInt = asIntN 8 x := fun x => by
    rw [Int8.toInt_ofInt]; exact bmod_eq_asIntN 8 (by decide) x
  refine ⟨_, rfl, hof, ?_⟩
  intro a b ha hb
  have ea : (Int8.ofInt a).toInt = a := by rw [hof]; exact asIntN_of_range 8 (by decide) a ha.1 ha.2
  have eb : (Int8.ofInt b).toInt = b := by rw [hof]; exact asIntN_of_range 8 (by decide) b hb.1 hb.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Int8.ofInt a + Int8.ofInt b).toInt = _
    rw [Int8.toInt_add, ea, eb, bmod_eq_asIntN 8 (by decide)]
  · show (Int8.ofInt a - Int8.ofInt b).toInt = _
    rw [Int8.toInt_sub, ea, eb, bmod_eq_asIntN 8 (by decide)]
  · show (Int8.ofInt a * Int8.ofInt b).toInt = _
    rw [Int8.toInt_mul, ea, eb, bmod_eq_asIntN 8 (by decide)]
  · show (Int8.ofInt a / Int8.ofInt b).toInt = _
    rw [int8_div_ts, ea, eb]
  · show (Int8.ofInt a % Int8.ofInt b).toInt = _
    rw [int8_mod_ts, ea, eb]
  · show decide (Int8.ofInt a < Int8.ofInt b) = _
    simp only [Int8.lt_iff_toInt_lt, ea, eb]
  · show decide (Int8.ofInt a ≤ Int8.ofInt b) = _
    simp only [Int8.le_iff_toInt_le, ea, eb]
  · show (Int8.ofInt a).toInt.toNat = _
    rw [ea]

theorem sops16_spec : ∃ o, sops 16 = some o ∧ (∀ x, o.ofInt x = asIntN 16 x) ∧
    ∀ a b, InR 16 a → InR 16 b →
      o.add a b = asIntN 16 (a + b) ∧ o.sub a b = asIntN 16 (a - b) ∧
      o.mul a b = asIntN 16 (a * b) ∧
      o.div a b = asIntN 16 (Correctness.Runtime.TS.sintDiv a b) ∧
      o.mod a b = asIntN 16 (Correctness.Runtime.TS.sintMod a b) ∧
      o.lt a b = decide (a < b) ∧ o.le a b = decide (a ≤ b) ∧ o.toNatClamp a = a.toNat := by
  have hof : ∀ x, (Int16.ofInt x).toInt = asIntN 16 x := fun x => by
    rw [Int16.toInt_ofInt]; exact bmod_eq_asIntN 16 (by decide) x
  refine ⟨_, rfl, hof, ?_⟩
  intro a b ha hb
  have ea : (Int16.ofInt a).toInt = a := by rw [hof]; exact asIntN_of_range 16 (by decide) a ha.1 ha.2
  have eb : (Int16.ofInt b).toInt = b := by rw [hof]; exact asIntN_of_range 16 (by decide) b hb.1 hb.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Int16.ofInt a + Int16.ofInt b).toInt = _
    rw [Int16.toInt_add, ea, eb, bmod_eq_asIntN 16 (by decide)]
  · show (Int16.ofInt a - Int16.ofInt b).toInt = _
    rw [Int16.toInt_sub, ea, eb, bmod_eq_asIntN 16 (by decide)]
  · show (Int16.ofInt a * Int16.ofInt b).toInt = _
    rw [Int16.toInt_mul, ea, eb, bmod_eq_asIntN 16 (by decide)]
  · show (Int16.ofInt a / Int16.ofInt b).toInt = _
    rw [int16_div_ts, ea, eb]
  · show (Int16.ofInt a % Int16.ofInt b).toInt = _
    rw [int16_mod_ts, ea, eb]
  · show decide (Int16.ofInt a < Int16.ofInt b) = _
    simp only [Int16.lt_iff_toInt_lt, ea, eb]
  · show decide (Int16.ofInt a ≤ Int16.ofInt b) = _
    simp only [Int16.le_iff_toInt_le, ea, eb]
  · show (Int16.ofInt a).toInt.toNat = _
    rw [ea]

theorem sops32_spec : ∃ o, sops 32 = some o ∧ (∀ x, o.ofInt x = asIntN 32 x) ∧
    ∀ a b, InR 32 a → InR 32 b →
      o.add a b = asIntN 32 (a + b) ∧ o.sub a b = asIntN 32 (a - b) ∧
      o.mul a b = asIntN 32 (a * b) ∧
      o.div a b = asIntN 32 (Correctness.Runtime.TS.sintDiv a b) ∧
      o.mod a b = asIntN 32 (Correctness.Runtime.TS.sintMod a b) ∧
      o.lt a b = decide (a < b) ∧ o.le a b = decide (a ≤ b) ∧ o.toNatClamp a = a.toNat := by
  have hof : ∀ x, (Int32.ofInt x).toInt = asIntN 32 x := fun x => by
    rw [Int32.toInt_ofInt]; exact bmod_eq_asIntN 32 (by decide) x
  refine ⟨_, rfl, hof, ?_⟩
  intro a b ha hb
  have ea : (Int32.ofInt a).toInt = a := by rw [hof]; exact asIntN_of_range 32 (by decide) a ha.1 ha.2
  have eb : (Int32.ofInt b).toInt = b := by rw [hof]; exact asIntN_of_range 32 (by decide) b hb.1 hb.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Int32.ofInt a + Int32.ofInt b).toInt = _
    rw [Int32.toInt_add, ea, eb, bmod_eq_asIntN 32 (by decide)]
  · show (Int32.ofInt a - Int32.ofInt b).toInt = _
    rw [Int32.toInt_sub, ea, eb, bmod_eq_asIntN 32 (by decide)]
  · show (Int32.ofInt a * Int32.ofInt b).toInt = _
    rw [Int32.toInt_mul, ea, eb, bmod_eq_asIntN 32 (by decide)]
  · show (Int32.ofInt a / Int32.ofInt b).toInt = _
    rw [int32_div_ts, ea, eb]
  · show (Int32.ofInt a % Int32.ofInt b).toInt = _
    rw [int32_mod_ts, ea, eb]
  · show decide (Int32.ofInt a < Int32.ofInt b) = _
    simp only [Int32.lt_iff_toInt_lt, ea, eb]
  · show decide (Int32.ofInt a ≤ Int32.ofInt b) = _
    simp only [Int32.le_iff_toInt_le, ea, eb]
  · show (Int32.ofInt a).toInt.toNat = _
    rw [ea]

theorem sops64_spec : ∃ o, sops 64 = some o ∧ (∀ x, o.ofInt x = asIntN 64 x) ∧
    ∀ a b, InR 64 a → InR 64 b →
      o.add a b = asIntN 64 (a + b) ∧ o.sub a b = asIntN 64 (a - b) ∧
      o.mul a b = asIntN 64 (a * b) ∧
      o.div a b = asIntN 64 (Correctness.Runtime.TS.sintDiv a b) ∧
      o.mod a b = asIntN 64 (Correctness.Runtime.TS.sintMod a b) ∧
      o.lt a b = decide (a < b) ∧ o.le a b = decide (a ≤ b) ∧ o.toNatClamp a = a.toNat := by
  have hof : ∀ x, (Int64.ofInt x).toInt = asIntN 64 x := fun x => by
    rw [Int64.toInt_ofInt]; exact bmod_eq_asIntN 64 (by decide) x
  refine ⟨_, rfl, hof, ?_⟩
  intro a b ha hb
  have ea : (Int64.ofInt a).toInt = a := by rw [hof]; exact asIntN_of_range 64 (by decide) a ha.1 ha.2
  have eb : (Int64.ofInt b).toInt = b := by rw [hof]; exact asIntN_of_range 64 (by decide) b hb.1 hb.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Int64.ofInt a + Int64.ofInt b).toInt = _
    rw [Int64.toInt_add, ea, eb, bmod_eq_asIntN 64 (by decide)]
  · show (Int64.ofInt a - Int64.ofInt b).toInt = _
    rw [Int64.toInt_sub, ea, eb, bmod_eq_asIntN 64 (by decide)]
  · show (Int64.ofInt a * Int64.ofInt b).toInt = _
    rw [Int64.toInt_mul, ea, eb, bmod_eq_asIntN 64 (by decide)]
  · show (Int64.ofInt a / Int64.ofInt b).toInt = _
    rw [int64_div_ts, ea, eb]
  · show (Int64.ofInt a % Int64.ofInt b).toInt = _
    rw [int64_mod_ts, ea, eb]
  · show decide (Int64.ofInt a < Int64.ofInt b) = _
    simp only [Int64.lt_iff_toInt_lt, ea, eb]
  · show decide (Int64.ofInt a ≤ Int64.ofInt b) = _
    simp only [Int64.le_iff_toInt_le, ea, eb]
  · show (Int64.ofInt a).toInt.toNat = _
    rw [ea]

/-- What the operations of the subset compute, at a width the IR evaluates. -/
theorem sops_spec {w : Nat} (hw : widthOk w = true) : ∃ o, sops w = some o ∧
    (∀ x, o.ofInt x = asIntN w x) ∧
    ∀ a b, InR w a → InR w b →
      o.add a b = asIntN w (a + b) ∧ o.sub a b = asIntN w (a - b) ∧
      o.mul a b = asIntN w (a * b) ∧
      o.div a b = asIntN w (Correctness.Runtime.TS.sintDiv a b) ∧
      o.mod a b = asIntN w (Correctness.Runtime.TS.sintMod a b) ∧
      o.lt a b = decide (a < b) ∧ o.le a b = decide (a ≤ b) ∧ o.toNatClamp a = a.toNat := by
  rcases widthOk_cases hw with rfl | rfl | rfl | rfl
  · exact sops8_spec
  · exact sops16_spec
  · exact sops32_spec
  · exact sops64_spec

theorem widthOk_pos {w : Nat} (hw : widthOk w = true) : 1 ≤ w := by
  rcases widthOk_cases hw with rfl | rfl | rfl | rfl <;> decide

theorem InR.asIntN {w : Nat} (hw : widthOk w = true) (x : Int) : InR w (asIntN w x) :=
  Correctness.Runtime.TS.asIntN_range w (widthOk_pos hw) x

/-! ## Operands -/

/-- An operand as the IR's `sint` arm sees it (`literalsAsSint`): a number literal is
read at the width. -/
def litS (w : Nat) : Val → Val
  | .nat n => .sint w ((sops w).map (·.ofInt (Int.ofNat n)) |>.getD 0)
  | .int i => .sint w ((sops w).map (·.ofInt i) |>.getD 0)
  | v => v

theorem literalsAsSint_eq (w : Nat) {o : String}
    (ho : o ≠ "of_nat" ∧ o ≠ "of_int" ∧ o ≠ "of_bool" ∧ o ≠ "of_uint" ∧ o ≠ "pow") (vs : List Val) :
    evalPrimArms.literalsAsSint w o vs = vs.map (litS w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  unfold evalPrimArms.literalsAsSint
  split
  all_goals first
    | (exfalso; simp_all; done)
    | (induction vs with
       | nil => rfl
       | cons v vs ih => simp only [List.map_cons, ih]; cases v <;> rfl)

/-- An operand of kind `sbig w` read by the IR's `sintOf`: its number is the host's. -/
theorem sintOf_litS {ty : Types} {w : Nat} (hw : widthOk w = true) {va : Val} {ta : TVal}
    (hk : RepK ty (.sbig w) va ta) {p : Program} {s s' : EvalState} {c : Nat} {i : Int}
    (h : runM (sintOf (litS w va)) p s = .ok ((c, i), s')) : ta = .big i ∧ InR w i ∧ s' = s := by
  obtain ⟨hrep, ⟨j, rfl, h0, h1⟩, -⟩ := hk
  obtain ⟨o, ho, hof, -⟩ := sops_spec hw
  have hr : InR w j := ⟨h0, h1⟩
  cases va with
  | nat m =>
    cases hrep
    simp only [litS, ho, Option.map_some, Option.getD_some, sintOf] at h
    obtain ⟨hcn, rfl⟩ := runM_pure_ok' h
    simp only [Prod.mk.injEq] at hcn
    obtain ⟨-, rfl⟩ := hcn
    rw [hof, Int.ofNat_eq_natCast, asIntN_of_range w (widthOk_pos hw) _ h0 h1]
    exact ⟨rfl, hr, rfl⟩
  | int k =>
    cases hrep
    simp only [litS, ho, Option.map_some, Option.getD_some, sintOf] at h
    obtain ⟨hcn, rfl⟩ := runM_pure_ok' h
    simp only [Prod.mk.injEq] at hcn
    obtain ⟨-, rfl⟩ := hcn
    rw [hof, asIntN_of_range w (widthOk_pos hw) _ h0 h1]
    exact ⟨rfl, hr, rfl⟩
  | sint b k =>
    cases hrep
    simp only [litS, sintOf] at h
    obtain ⟨hcn, rfl⟩ := runM_pure_ok' h
    simp only [Prod.mk.injEq] at hcn
    obtain ⟨-, rfl⟩ := hcn
    exact ⟨rfl, hr, rfl⟩
  | _ => all_goals (simp only [litS, sintOf] at h; exact (runM_failWith_ne h).elim)

/-! ## The arms -/

section arms
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem arms_sint {w : Nat} {o : String}
    (ho : o ≠ "of_nat" ∧ o ≠ "of_int" ∧ o ≠ "of_bool" ∧ o ≠ "of_uint" ∧ o ≠ "pow") {vs : List Val}
    (h : runM (evalPrimArms ap (.sint w o) vs) p s = .ok (v, s')) :
    runM (evalPrimArms.sintPrim w o (vs.map (litS w))) p s = .ok (v, s') := by
  unfold evalPrimArms at h; dsimp only at h
  rw [literalsAsSint_eq w ho] at h
  exact h

theorem sint2_run {ty : Types} {w : Nat} (hw : widthOk w = true) {f : Nat × Int → Nat × Int → Val}
    {a b : Val} {ta tb : TVal} (ha : RepK ty (.sbig w) a ta) (hb : RepK ty (.sbig w) b tb)
    (h : runM (do let x ← sintOf (litS w a); let y ← sintOf (litS w b); pure (f x y)
      : EvalM Val) p s = .ok (v, s')) :
    ∃ c1 c2 : Nat, ∃ x y : Int, ta = .big x ∧ tb = .big y ∧ InR w x ∧ InR w y ∧
      v = f (c1, x) (c2, y) := by
  obtain ⟨⟨c1, x⟩, ⟨c2, y⟩, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  obtain ⟨rfl, hx', -⟩ := sintOf_litS hw ha hx
  obtain ⟨rfl, hy', -⟩ := sintOf_litS hw hb hy
  exact ⟨c1, c2, x, y, rfl, rfl, hx', hy', rfl⟩

/-- The binary operations of the subset. -/
theorem sint_bin_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {o : String} {a b : Val}
    {ta tb : TVal} (ha : RepK ty (.sbig w) a ta) (hb : RepK ty (.sbig w) b tb)
    (ho : o = "add" ∨ o = "sub" ∨ o = "mul" ∨ o = "div" ∨ o = "mod" ∨ o = "eq" ∨ o = "lt" ∨ o = "le")
    (h : runM (evalPrimArms ap (.sint w o) [a, b]) p s = .ok (v, s')) :
    ∃ x y : Int, ta = .big x ∧ tb = .big y ∧ InR w x ∧ InR w y ∧
      (o = "add" → v = .sint w (asIntN w (x + y))) ∧ (o = "sub" → v = .sint w (asIntN w (x - y))) ∧
      (o = "mul" → v = .sint w (asIntN w (x * y))) ∧
      (o = "div" → v = .sint w (asIntN w (Correctness.Runtime.TS.sintDiv x y))) ∧
      (o = "mod" → v = .sint w (asIntN w (Correctness.Runtime.TS.sintMod x y))) ∧
      (o = "eq" → v = .bool (decide (x = y))) ∧ (o = "lt" → v = .bool (decide (x < y))) ∧
      (o = "le" → v = .bool (decide (x ≤ y))) := by
  have ho' : o ≠ "of_nat" ∧ o ≠ "of_int" ∧ o ≠ "of_bool" ∧ o ≠ "of_uint" ∧ o ≠ "pow" := by
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 := arms_sint ho' h
  obtain ⟨u, hu, -, hops⟩ := sops_spec hw
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, evalPrimArms.sintPrim, hu] at h2 <;>
    obtain ⟨c1, c2, x, y, rfl, rfl, hx, hy, rfl⟩ := sint2_run hw ha hb h2 <;>
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := hops x y hx hy <;>
    exact ⟨x, y, rfl, rfl, hx, hy, by simp [e1, e2, e3, e4, e5, e6, e7]⟩

theorem sint_to_int_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {a : Val} {ta : TVal}
    (ha : RepK ty (.sbig w) a ta)
    (h : runM (evalPrimArms ap (.sint w "to_int") [a]) p s = .ok (v, s')) :
    ∃ x : Int, ta = .big x ∧ InR w x ∧ v = .int x := by
  have h2 := arms_sint (o := "to_int") (by decide) h
  obtain ⟨u, hu, -⟩ := sops_spec hw
  simp only [List.map_cons, List.map_nil, evalPrimArms.sintPrim, hu] at h2
  obtain ⟨⟨c, x⟩, s1, hx, rfl, -⟩ := un_arm h2
  obtain ⟨rfl, hx', -⟩ := sintOf_litS hw ha hx
  exact ⟨x, rfl, hx', rfl⟩

theorem sint_to_nat_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {a : Val} {ta : TVal}
    (ha : RepK ty (.sbig w) a ta)
    (h : runM (evalPrimArms ap (.sint w "to_nat") [a]) p s = .ok (v, s')) :
    ∃ x : Int, ta = .big x ∧ v = .nat x.toNat := by
  have h2 := arms_sint (o := "to_nat") (by decide) h
  obtain ⟨u, hu, -, hops⟩ := sops_spec hw
  simp only [List.map_cons, List.map_nil, evalPrimArms.sintPrim, hu] at h2
  obtain ⟨⟨c, x⟩, s1, hx, rfl, -⟩ := un_arm h2
  obtain ⟨rfl, hx', -⟩ := sintOf_litS hw ha hx
  obtain ⟨-, -, -, -, -, -, -, e⟩ := hops x x hx' hx'
  exact ⟨x, rfl, by rw [e]⟩

theorem sint_to_sint_sem {ty : Types} {w m : Nat} (hw : widthOk w = true) (hm : widthOk m = true)
    {a : Val} {ta : TVal} (ha : RepK ty (.sbig w) a ta)
    (h : runM (evalPrimArms ap (.sint w ("to_sint" ++ toString m)) [a]) p s = .ok (v, s')) :
    ∃ x : Int, ta = .big x ∧ v = .sint m (asIntN m x) := by
  have hne : ("to_sint" ++ toString m) ≠ "of_nat" ∧ ("to_sint" ++ toString m) ≠ "of_int" ∧
      ("to_sint" ++ toString m) ≠ "of_bool" ∧ ("to_sint" ++ toString m) ≠ "of_uint" ∧
      ("to_sint" ++ toString m) ≠ "pow" := by
    rcases widthOk_cases hm with rfl | rfl | rfl | rfl <;> decide
  have h2 := arms_sint hne h
  obtain ⟨u, hu, -⟩ := sops_spec hw
  obtain ⟨um, hum, hofm, -⟩ := sops_spec hm
  rcases widthOk_cases hm with rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons, List.map_nil, evalPrimArms.sintPrim, hu, evalPrimArms.sintTo,
      wrapSigned] at h2 <;>
    simp only [hum, Option.map_some] at h2 <;>
    obtain ⟨⟨c, x⟩, s1, hx, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2 <;>
    obtain ⟨rfl, -, -⟩ := sintOf_litS hw ha hx <;>
    obtain ⟨rfl, -⟩ := runM_pure_ok' h3 <;>
    exact ⟨x, rfl, by rw [hofm]⟩

theorem sint_of_sem {ty : Types} {w : Nat} (hw : widthOk w = true) {o : String}
    (ho : o = "of_nat" ∨ o = "of_int") {a : Val} {ta : TVal} (ha : Rep ty a ta)
    (h : runM (evalPrimArms ap (.sint w o) [a]) p s = .ok (v, s')) :
    ∃ x : Int, ta = .big x ∧ v = .sint w (asIntN w x) := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨u, hu, hof, -⟩ := sops_spec hw
  rcases ho with rfl | rfl
  · simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, hu] at h
    obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := natOf_ok hx
    obtain ⟨rfl, -⟩ := runM_pure_ok' h2
    cases ha
    exact ⟨x, rfl, by rw [hof]; rfl⟩
  · simp only [evalPrimArms.literalsAsSint, evalPrimArms.sintPrim, hu] at h
    obtain ⟨x, s1, hx, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨hv, rfl⟩ := intOf_ok hx
    obtain ⟨rfl, -⟩ := runM_pure_ok' h2
    rcases hv with rfl | ⟨n, rfl, rfl⟩
    · cases ha; exact ⟨x, rfl, by rw [hof]⟩
    · cases ha; exact ⟨_, rfl, by rw [hof]⟩
end arms

theorem RepK.sint {ty : Types} {w : Nat} (hw : widthOk w = true) (x : Int) :
    RepK ty (.sbig w) (.sint w (asIntN w x)) (.big (asIntN w x)) :=
  ⟨Rep.sint w _, ⟨_, rfl, (InR.asIntN hw x).1, (InR.asIntN hw x).2⟩, trivial⟩

end Correctness.Target.TS.K
