import Correctness.Eval.PrimsTac

/-!
# Fixed-width primitives: `uint`, `sint` (proposals/proofs-0.8.md, M1)

`evalPrimArms.uintPrim` and `sintPrim` (the `where` helpers of
`evalPrimArms`, Leanto/IR/EvalPrim.lean) take no closure: their arms are
fuel-free, so they are `Equiv`. Their arms are one `do` block each, over
`uintOf`/`sintOf`/`natOf` and Lean's own `UIntN`/`IntN` operations.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

theorem equiv_uintOfNat (bits n : Nat) : Equiv (uintOfNat bits n) := by
  unfold uintOfNat
  split
  all_goals first | exact equiv_pure _ | exact equiv_refuse _ _

theorem equiv_sintBitcast (from_ to_ n : Nat) : Equiv (evalPrimArms.sintBitcast from_ to_ n) := by
  unfold evalPrimArms.sintBitcast
  repeat' split
  all_goals first | exact equiv_pure _ | exact equiv_refuse _ _

theorem equiv_sintTo (from_ to_ : Nat) (i : Int) : Equiv (evalPrimArms.sintTo from_ to_ i) := by
  unfold evalPrimArms.sintTo
  split
  · exact equiv_pure _
  · exact equiv_refuse _ _

set_option maxHeartbeats 1000000 in
theorem equiv_uintPrim (bits : Nat) (op : String) (args : List Val) :
    Equiv (evalPrimArms.uintPrim bits op args) := by
  unfold evalPrimArms.uintPrim
  repeat' split
  all_goals repeat' (first | solve_equiv_leaf | exact equiv_uintOfNat _ _ | exact equiv_sintBitcast _ _ _ | refine equiv_bind ?_ (fun _ => ?_))

set_option maxHeartbeats 1000000 in
theorem equiv_sintPrim (bits : Nat) (op : String) (args : List Val) :
    Equiv (evalPrimArms.sintPrim bits op args) := by
  unfold evalPrimArms.sintPrim
  repeat' split
  all_goals repeat' (first | solve_equiv_leaf | exact equiv_uintOfNat _ _ | exact equiv_sintTo _ _ _ | refine equiv_bind ?_ (fun _ => ?_))

theorem arm_uint {n : Nat} (G : Nat → Val → List Val → EvalM Val)
    (bits : Nat) (op : String) (args : List Val) :
    GoodAt (fun j => evalPrimArms (G j) (Prim.uint bits op) args) n := by
  unfold evalPrimArms
  dsimp only
  exact goodAt_const (equiv_uintPrim _ _ _) n

theorem arm_sint {n : Nat} (G : Nat → Val → List Val → EvalM Val)
    (bits : Nat) (op : String) (args : List Val) :
    GoodAt (fun j => evalPrimArms (G j) (Prim.sint bits op) args) n := by
  unfold evalPrimArms
  dsimp only
  exact goodAt_const (equiv_sintPrim _ _ _) n

end Correctness.Eval
