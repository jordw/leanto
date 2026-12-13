import Correctness.Passes.MachineEval
import Correctness.Eval.Fuel

/-!
# Larger depth indices give the same results (for `MachineEval`)

`DepthMono` (`MachineEval.lean`) is what the big-step rules of the Machine proofs use: a run
that returns at depth `d` returns the same at any larger depth. `Correctness/Eval/Fuel.lean`
proves more (`GoodAt`: the same with extra fuel too) for every depth-indexed function of the
evaluator, conditional on `ProbeZero` (its module comment); the case of no extra fuel is
`DepthMono`. So every theorem of the Machine proofs that takes `DepthMono` holds under
`ProbeZero` with this instance, and under nothing else.
-/

namespace Correctness.Passes

open Leanto.IR Leanto.IR.Eval Correctness.Eval

theorem goodAt_ok {α : Type} {F : Nat → EvalM α} {n : Nat} (h : GoodAt F n) (d d' : Nat) (p : Program)
    (s : EvalState) (r : α × EvalState) (hd : d ≤ n) (hdd : d ≤ d') (hr : runM (F d) p s = .ok r) :
    runM (F d') p s = .ok r := by
  have hNF : NF (runM (F d) p s) := by
    intro e he; rw [hr] at he; cases he
  have := h d d' p s 0 hd hdd hNF
  rw [hr] at this
  obtain ⟨a, s1⟩ := r
  simpa [shiftS, shiftR] using this

theorem depthMono_of_probeZero (hZ : ProbeZero) : DepthMono where
  expr_ env e d d' p s r hdd hr := goodAt_ok ((inv_all hZ d).1 env e) d d' p s r (Nat.le_refl _) hdd hr
  stmt_ env st d d' p s r hdd hr :=
    goodAt_ok ((inv_all hZ d).2.2.2.2.2.2.1 env st) d d' p s r (Nat.le_refl _) hdd hr
  block_ env b d d' p s r hdd hr :=
    goodAt_ok ((inv_all hZ d).2.2.2.2.2.1 env b) d d' p s r (Nat.le_refl _) hdd hr
  scoped_ outer inner b d d' p s r hdd hr :=
    goodAt_ok ((inv_all hZ d).2.2.2.2.1 outer inner b) d d' p s r (Nat.le_refl _) hdd hr
  loop_ outer b d d' p s r hdd hr :=
    goodAt_ok ((inv_all hZ d).2.2.2.2.2.2.2 outer b) d d' p s r (Nat.le_refl _) hdd hr
  call_ dec args d d' p s r hdd hr :=
    goodAt_ok ((inv_all hZ d).2.1 dec args) d d' p s r (Nat.le_refl _) hdd hr

end Correctness.Passes
