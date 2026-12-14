import Correctness.Passes.MachineLoop

/-!
# Machine: the statement of the whole-pass theorem, and the stack invariant it needs

Nothing here is a theorem about `Machine.transform`; this file states what would have to be
proved, so that what is and is not proved (`Correctness/Passes/Machine.lean`) is exact.

## The goal

`Sim P P'`: every call that `P` answers, `P'` answers the same, with some fuel. Fuel is the
only thing allowed to differ (a run out of fuel is no result, so `Sim` says nothing about it).
The theorem wanted is `Sim P P'` for `P'` = `P` with every group `transform` accepts replaced by
its `Out`s (`body`, and for a hybrid the `.rec` and `.loop` functions it adds).

## The stack invariant

A frames machine runs a call `f a₁ … aₙ` as one loop over its states. At the top of a trip the
loop's environment holds `pc`, `frames` and one list per type (`stackFor`). What they hold is
determined by the *pending calls* `K`, the calls the recursion has made and not yet returned
from, innermost first:

* `frames` is the list of `Pend.k` of `K` (the state number to return to), innermost on top;
* the stack of a type is, for each pending call innermost first, what it saved of that type,
  last pushed first (`saved` in push order, popped in reverse by `contState`).

`StackInv` is that, for every stack name at once. The arguments of the call about to run are
on the stacks too (above the pending calls' contents): `args_roundtrip` is the proof that
`jump` then `entryState` takes exactly them off.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval

/-- A pending call as the stacks see it: the state to return to, and the values the caller
saved with the name of the stack each went on, in push order. -/
structure Pend where
  k : Nat
  saved : List (String × Val)

/-- What the stack named `n` holds for the pending calls `K` (innermost first): each call's
saved values for `n`, last pushed first. -/
def stackOf (n : String) : List Pend → List Val
  | [] => []
  | q :: K => ((q.saved.filter (·.1 == n)).reverse.map (·.2)) ++ stackOf n K

/-- The invariant of the loop's environment at the top of a trip, for the pending calls `K`:
`frames` holds their return states, innermost on top, and every stack holds what they saved. -/
def StackInv (frames : String) (stacks : List String) (K : List Pend) (env : Env) : Prop :=
  env.lookup frames = some (.list (K.map fun q => Val.nat q.k)) ∧
    ∀ n ∈ stacks, env.lookup n = some (.list (stackOf n K))

/-- At the bottom of the recursion nothing is pending: every stack is empty. -/
theorem stackInv_nil_stacks {frames : String} {stacks : List String} {env : Env}
    (h : StackInv frames stacks [] env) : ∀ n ∈ stacks, env.lookup n = some (.list []) := by
  intro n hn; simpa [stackOf] using h.2 n hn

/-- Returning into the innermost pending call pops its frame and its saved values. -/
theorem stackOf_cons (n : String) (q : Pend) (K : List Pend) :
    stackOf n (q :: K) = ((q.saved.filter (·.1 == n)).reverse.map (·.2)) ++ stackOf n K := rfl

/-- The whole-pass statement: `P'` answers every call `P` answers, the same, with some fuel
(`evalCall` of Leanto/IR/Eval.lean, the total evaluator). -/
def Sim (P P' : Program) : Prop :=
  ∀ (f : Lean.Name) (args : List Val) (fuel : Nat) (r : Val),
    evalCall P f args fuel = .ok r → ∃ fuel', evalCall P' f args fuel' = .ok r

theorem Sim.refl (P : Program) : Sim P P := fun _ _ fuel _ h => ⟨fuel, h⟩

theorem Sim.trans {P Q R : Program} (h1 : Sim P Q) (h2 : Sim Q R) : Sim P R := by
  intro f args fuel r h
  obtain ⟨f1, h1'⟩ := h1 f args fuel r h
  exact h2 f args f1 r h1'

end Correctness.Passes
