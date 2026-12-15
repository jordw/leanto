import Correctness.Target.TS.Rep

/-!
# What the translator does with an `opq` primitive (proofs-0.8, link 3)

`opqTpl` (`Leanto/Backend/TSLower.lean`) writes a primitive of `opqOps` as one `opq` node
whose operands are the lowered operands, each wrapped in the parentheses its place needs.
The proof uses only that: the shape of the node, and that the operand trees are the lowered
operands up to those parentheses.
-/

namespace Correctness.Target.TS

open Leanto.IR
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower

/-- The tree `a` is the lowered operand `r` in the parentheses its place in the written
TypeScript needs. -/
abbrev ArgOf (r : TExpr × Nat) (a : TExpr) : Prop :=
  ∃ m, a = wrapP r m ∨ a = .paren (wrapP r m)

/-- Each tree of the second list is the lowered operand of the first, in order. -/
def ArgsOf : List (TExpr × Nat) → List TExpr → Prop
  | [], [] => True
  | r :: rs, a :: as => ArgOf r a ∧ ArgsOf rs as
  | _, _ => False

theorem startsNeg_arg (a : TExpr × Nat) (m : Nat) :
    ArgOf a (if startsNeg (wrapP a m) = true then .paren (wrapP a m) else wrapP a m) := by
  split
  · exact ⟨m, Or.inr rfl⟩
  · exact ⟨m, Or.inl rfl⟩

theorem opqTpl_shape {op : Prim} {rs : List (TExpr × Nat)} {r : TExpr × Nat}
    (h : opqTpl op rs = some r) :
    ∃ args form p, r = (.opq op args form, p) ∧ ArgsOf rs args ∧ rs.length = opArity op := by
  unfold opqTpl at h
  split at h
  all_goals first
    | (exfalso; simp at h; done)
    | skip
  all_goals dsimp only at h
  all_goals (try split at h)
  all_goals (obtain rfl := (Option.some.inj h).symm)
  all_goals refine ⟨_, _, _, rfl, ?_, by rfl⟩
  all_goals (try simp only [ArgsOf, and_true])
  all_goals repeat' (first
    | exact trivial
    | refine And.intro ?_ ?_
    | exact ⟨_, Or.inl rfl⟩
    | exact ⟨_, Or.inr rfl⟩
    | exact ⟨0, Or.inl (by simp [wrapP, wrap])⟩)

theorem lowerEs_length {cx : Cx} : ∀ {as : List Expr} {rs : List (TExpr × Nat)},
    lowerEs cx as = some rs → rs.length = as.length
  | [], rs, h => by simp only [lowerEs, Option.some.injEq] at h; subst h; rfl
  | a :: as, rs, h => by
    simp only [lowerEs] at h
    cases hx : lowerE cx a with
    | none => simp [hx] at h
    | some x =>
      cases hxs : lowerEs cx as with
      | none => simp [hx, hxs] at h
      | some xs =>
        simp only [hx, hxs] at h
        have h' : x :: xs = rs := Option.some.inj h
        subst h'
        simp [lowerEs_length hxs]

theorem primTpl_opq {op : Prim} (hop : OpqOp op) (rs : List (TExpr × Nat)) :
    primTpl op rs = opqTpl op rs := by
  cases op <;> first | (exfalso; revert hop; decide) | rfl | (exfalso; exact Bool.false_ne_true hop)

theorem lowerE_opq {cx : Cx} {op : Prim} {as : List Expr} {r : TExpr × Nat}
    (hop : OpqOp op) (h : lowerE cx (.prim op as) = some r) :
    ∃ rs, lowerEs cx as = some rs ∧ opqTpl op rs = some r := by
  simp only [lowerE] at h
  cases hrs : lowerEs cx as with
  | none => simp [hrs] at h
  | some rs =>
    simp only [hrs] at h
    exact ⟨rs, rfl, by rw [← primTpl_opq hop]; exact h⟩

end Correctness.Target.TS
