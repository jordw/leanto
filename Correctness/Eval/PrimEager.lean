import Leanto.IR.Eval

/-!
# A primitive other than the lazy `&&` and `||` evaluates its arguments first

`evalExprD` short-circuits `bool_and` and `bool_or` of two operands (Leanto/IR/Eval.lean,
"Short-circuit"); every other primitive evaluates all its arguments, left to right, and then
applies `evalPrim`. The passes' proofs use this equation for the primitives they build or
read.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- The primitives the evaluator does not short-circuit. -/
def Eager (op : Prim) : Prop := op ≠ .bool_and ∧ op ≠ .bool_or

theorem evalExprD_prim (d : Nat) (env : Env) (op : Prim) (args : List Expr)
    (h : Eager op ∨ args.length ≠ 2) :
    evalExprD (d+1) env (.prim op args) =
      (args.mapM (evalExprD d env) >>= fun vs => evalPrim (applyValD d) op vs) := by
  rcases h with h | h
  · cases op <;> first | rfl | (exfalso; simp_all [Eager])
  · match args, h with
    | [], _ => cases op <;> rfl
    | [_], _ => cases op <;> rfl
    | _ :: _ :: _ :: _, _ => cases op <;> rfl

end Correctness.Eval
