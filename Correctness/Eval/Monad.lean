import Leanto.IR.Eval

/-!
# Fuel monotonicity: the monad and the `Good` predicate

Generic plumbing for `Correctness/Eval/Fuel.lean`. A run of an `EvalM` action
returns `Except Fault (α × EvalState)`. A result is *fuel-free* (`NF`) when it
is not the out-of-fuel fault: only fuel-free results carry a claim. Shifting a
state's fuel by `k` is the only change a larger budget makes to a run that does
not run out (`shiftS`), and `Good` says a depth-indexed family behaves so.
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- The result of running an action from a state. -/
abbrev Res (α : Type) := Except Fault (α × EvalState)

/-- Run an action of the evaluator's monad from a state. -/
abbrev runM {α : Type} (c : EvalM α) (p : Program) (s : EvalState) : Res α :=
  (c.run p).run s

/-- The out-of-fuel fault: the message `tick` and the depth index both raise. -/
def IsFuelFault (e : Fault) : Prop :=
  e.kind = .failed ∧ e.msg = "fuel exhausted (a non-terminating evaluation, or a budget too small)"

/-- A result that is not the out-of-fuel fault. -/
def NF {α : Type} (r : Res α) : Prop :=
  ∀ e, r = .error e → ¬ IsFuelFault e

/-- A state with `k` more units of fuel and everything else the same. -/
def shiftS (s : EvalState) (k : Nat) : EvalState := { s with fuel := s.fuel + k }

/-- A result with the fuel of its final state shifted by `k`. -/
def shiftR {α : Type} : Res α → Nat → Res α
  | .ok (a, s1), k => .ok (a, shiftS s1 k)
  | .error e, _ => .error e

/-- The bind of the monad, run: definitional. -/
theorem bind_run_eq {α β : Type} (x : EvalM α) (f : α → EvalM β) (p : Program) (s : EvalState) :
    ((x >>= f).run p).run s = match (x.run p).run s with
      | .error e => .error e
      | .ok (a, s1) => (f a |>.run p).run s1 := by
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind]
  generalize x p s = r
  cases r with
  | error e => rfl
  | ok v => rfl

/-- The bind of the monad, run, when the first action returns. -/
theorem runM_bind_ok {α β : Type} (x : EvalM α) (f : α → EvalM β) (p : Program) (s : EvalState)
    (a : α) (s1 : EvalState) (h : runM x p s = .ok (a, s1)) :
    runM (x >>= f) p s = runM (f a) p s1 := by
  unfold runM at *
  rw [bind_run_eq, h]

/-- The bind of the monad, run, when the first action fails. -/
theorem runM_bind_error {α β : Type} (x : EvalM α) (f : α → EvalM β) (p : Program) (s : EvalState)
    (e : Fault) (h : runM x p s = .error e) :
    runM (x >>= f) p s = .error e := by
  unfold runM at *
  rw [bind_run_eq, h]

end Correctness.Eval
