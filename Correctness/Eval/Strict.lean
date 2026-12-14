import Leanto.IR.Eval

/-!
# Strict primitives

The IR evaluator evaluates `bool_and` and `bool_or` on two operands lazily; every
other primitive, and those on any other number of operands, is strict: all operands run,
left to right, then the primitive. `eval_prim_strict` is the unfolding of the strict case.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- The operators that are evaluated strictly: all but a two-operand `&&` / `||`. -/
def Strict {α : Type} (op : Prim) (as : List α) : Prop :=
  ¬ ((op = .bool_and ∨ op = .bool_or) ∧ as.length = 2)

theorem eval_prim_strict (d : Nat) (env : Env) (op : Prim) (as : List Expr) (h : Strict op as) :
    evalExprD (d + 1) env (.prim op as) =
      (as.mapM (evalExprD d env) >>= fun vs => evalPrim (applyValD d) op vs) := by
  unfold Strict at h
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩ <;> cases op <;> first | rfl | (exfalso; exact h (by simp))

end Correctness.Eval
