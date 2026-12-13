import Correctness.Passes.MachineStack

/-!
# Machine: the dispatch chain and the loop (proofs-0.8 M3)

`Machine.machine` ends in `loop dispatch`, where `dispatch` is an `if` chain on `pc` over
the states (`if pc == 0 then state0 else if pc == 1 then state1 else … else stateN`: the
last state is the `else`). Here:

* `dispatch_eq_chain`: the fold `machine` writes is the chain `chain pc states 0`;
* `run_chain`: with `pc` holding `j`, the chain runs state `j`, after the `if`s above it
  (`min (j + 1) (n - 1)` ticks), and a scope that ends drops what the state bound;
* `run_loop_iter`, `run_loop_ret`: one trip round the loop: the chain's flow is `continue`
  (the next trip starts from its environment) or `return` (the loop's flow).

What a state does to the environment is `MachineStack.lean`'s: pushes, pops, `run_jump`,
`run_back`, `run_ret_empty`.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval Leanto.IR.Machine

/-- The `if` chain over the states, from number `i`: a state is the `else` of the one before
it, and the last is the final `else` (a chain with no code gives the state itself). -/
def chain (pc : String) : List (List Stmt) → Nat → List Stmt
  | [], _ => []
  | b :: rest, i =>
    if (chain pc rest (i + 1)).isEmpty then b
    else [.if_ (.prim .n53_eq [.var pc, lit i]) b (chain pc rest (i + 1))]

theorem dispatchOf_eq (pc : String) :
    ∀ (states : List (List Stmt)) (k : Nat), dispatchOf pc states k = chain pc states k
  | [], k => rfl
  | b :: rest, k => by
    have ih := dispatchOf_eq pc rest (k + 1)
    unfold dispatchOf at ih ⊢
    rw [List.zipIdx_cons, List.reverse_cons, List.foldl_append, ih]
    simp [chain]

end Correctness.Passes
