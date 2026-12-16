import Leanto.Denote
import Correctness.Target.TS.IRInv

/-!
# Link 1: `Float` and `Char` primitives

`denFC` (Leanto/Denote.lean) gives each `Float` and `Char` primitive the Lean
function the evaluator's arm runs (Leanto/IR/EvalPrim.lean): `Float.add`,
`Float.ofScientific`, `Float.beq`, `Char.ofNat`, … A `Float` is encoded as
itself (`.float x`), a `Char` as itself (`.char c`). No fact about IEEE-754
arithmetic is needed or assumed: both sides apply the same Lean function.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval

section
variable {U : Univ}

set_option hygiene false in
/-- Run the arm on the encoded arguments down to its `pure`, and compare. -/
local macro "fc_run" : tactic => `(tactic| (
  simp only [Option.some.injEq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  simp only [encs] at hr
  unfold evalPrimArms at hr
  simp only [enc, floatOf, natOf, intOf, boolOf, charOf, pure_bind] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  rfl))

/-- **A `Float` or `Char` primitive is the evaluator's.** -/
theorem denFC_sound {op : Prim} {t : STy} {ts : List STy} {f : Ts U.M ts → t.T U.M}
    (h : denFC (U := U) op t = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  cases t <;> simp only [denFC, reduceCtorEq] at h
  all_goals (split at h <;> first | fc_run | simp at h)

end

end Correctness.Transcription
