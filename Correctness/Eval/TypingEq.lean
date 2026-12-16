import Leanto.IR.Typing

/-!
# The check's type equality is equality

`Ty.eqb` (Leanto/IR/Typing.lean) is structural, so it is equality: `true`
exactly on equal types. The check compares types with it, so a comparison
that passes gives an equation the typing proofs can rewrite with.
-/

namespace Leanto.IR.Typing

open Leanto.IR

mutual
theorem _root_.Leanto.IR.Ty.eq_of_eqb : ∀ {a b : Ty}, Ty.eqb a b = true → a = b
  | a, b, h => by
    cases a <;> cases b <;> simp only [Ty.eqb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      reduceCtorEq, Ty.uint.injEq, Ty.sint.injEq, Ty.list.injEq, Ty.array.injEq, Ty.option.injEq,
      Ty.except.injEq, Ty.prod.injEq, Ty.map.injEq, Ty.tmap.injEq, Ty.fn.injEq, Ty.named.injEq,
      Ty.var.injEq, Ty.bounded.injEq] at h ⊢ <;>
      first
      | exact h
      | exact Ty.eq_of_eqb h
      | exact ⟨Ty.eq_of_eqb h.1, Ty.eq_of_eqb h.2⟩
      | exact ⟨Ty.eqs_of_eqbs h.1, Ty.eq_of_eqb h.2⟩
      | exact ⟨h.1, Ty.eqs_of_eqbs h.2⟩
      | trivial
theorem _root_.Leanto.IR.Ty.eqs_of_eqbs : ∀ {a b : List Ty}, Ty.eqbs a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Ty.eqbs, Bool.and_eq_true] at h; rw [Ty.eq_of_eqb h.1, Ty.eqs_of_eqbs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.eqbs] at h
end

mutual
theorem _root_.Leanto.IR.Ty.eqb_self : ∀ a : Ty, Ty.eqb a a = true
  | .uint b | .sint b | .var b | .bounded b => beq_self_eq_true b
  | .list a | .array a | .option a => Ty.eqb_self a
  | .except a b | .prod a b | .map a b | .tmap a b =>
    show (Ty.eqb a a && Ty.eqb b b) = true by rw [Ty.eqb_self a, Ty.eqb_self b]; rfl
  | .fn as r => show (Ty.eqbs as as && Ty.eqb r r) = true by rw [Ty.eqbs_self as, Ty.eqb_self r]; rfl
  | .named n as => show (decide (n = n) && Ty.eqbs as as) = true by rw [Ty.eqbs_self as]; simp
  | .nat | .int | .bool | .string | .unit | .float | .char | .index | .strBuf => rfl
theorem _root_.Leanto.IR.Ty.eqbs_self : ∀ a : List Ty, Ty.eqbs a a = true
  | [] => rfl
  | a :: as => by simp only [Ty.eqbs, Ty.eqb_self a, Ty.eqbs_self as, Bool.and_self]
end

theorem _root_.Leanto.IR.Ty.eqb_iff {a b : Ty} : Ty.eqb a b = true ↔ a = b :=
  ⟨Ty.eq_of_eqb, fun h => h ▸ Ty.eqb_self a⟩

end Leanto.IR.Typing
