import Leanto.Denote
import Correctness.Target.TS.IRInv

/-!
# Link 1: more `Nat`, `Int`, `String`, `List` and `Option` primitives

`denMisc` (Leanto/Denote.lean) gives `max`, `min`, `repr`, `Int.neg`,
`String.length`, `List.range`, `List.reverse`, `List.append`, `some`,
`Option.getD`, `isSome`, `isNone`, `none`, `List.take`, `List.drop`,
`List.headD` and `String.intercalate` the Lean functions the transcription
prints. Each is the evaluator's arm (Leanto/IR/EvalPrim.lean) on encoded
arguments.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval

theorem strOf_mapM (ss : List String) :
    List.mapM strOf (ss.map Val.str) = (pure ss : EvalM (List String)) := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

section
variable {U : Univ}

set_option hygiene false in
/-- Run the arm on the encoded arguments, down to its `pure`. -/
local macro "misc_run" : tactic => `(tactic| (
  simp only [Option.some.injEq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  simp only [encs] at hr
  unfold evalPrimArms at hr
  simp only [enc, natOf, intOf, strOf, optOf, seqOf, pure_bind] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr))

/-- **A primitive of `denMisc` is the evaluator's.** -/
theorem denMisc_sound {op : Prim} {t : STy} {hs : Option (List STy)} {ts : List STy}
    {f : Ts U.M ts → t.T U.M}
    (h : denMisc (U := U) op t hs = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrimArms ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  unfold denMisc at h
  split at h
  · misc_run; rfl
  · misc_run; rfl
  · misc_run; rfl
  · misc_run; rfl
  · misc_run; rfl
  · -- list_range
    misc_run; rfl
  · -- list_reverse
    misc_run; simp [seqVal, enc, List.map_reverse]
  · -- list_append
    misc_run; simp [seqVal, enc, List.map_append]
  · -- option_some
    misc_run; rfl
  · -- option_get_d
    misc_run
    obtain ⟨o, d, _⟩ := x
    cases o <;> rfl
  · split at h
    · misc_run; simp [enc]
    · simp at h
  · split at h
    · misc_run; simp [enc]
    · simp at h
  · -- option_none
    misc_run; rfl
  · -- list_take
    misc_run; simp [seqVal, enc, List.map_take]
  · -- list_dropn
    misc_run; simp [seqVal, enc, List.map_drop]
  · -- list_head_d
    misc_run
    obtain ⟨l, d, _⟩ := x
    cases l <;> rfl
  · -- string_intercalate
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    simp only [encs] at hr
    unfold evalPrimArms at hr
    simp only [enc, listOf, strOf_mapM, strOf, pure_bind] at hr
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr
    rfl
  · simp at h

end

end Correctness.Transcription
