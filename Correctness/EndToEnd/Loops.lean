import Correctness.EndToEnd.Transcription
import Correctness.Passes.TailLoopRel

/-!
# Link 2 for the self tail call loop: the program the trees are checked against

`gen` checks each backend's trees against `withLoops plain gs`
(Leanto/IR/TailLoopCheck.lean, Leanto/Cli.lean's `endToEndGaps`): the plain
program with the self tail call loops lowering made, each checked against
its plain declaration. Every backend's end-to-end theorem
(`go_end_to_end`, `java_end_to_end`, ...) takes the program its trees are
checked against and `TranscriptionFaithful` on that program. Link 1 proves it
on the plain program; here it moves to `withLoops plain gs`, because a call
of that program that returns, returns the same in the plain one
(`withLoops_evalCall`, Correctness/Passes/TailLoopRel.lean).

So `X_end_to_end (p := withLoops plain gs) hok hval (transcriptionFaithful_withLoops gs hT)`
is the theorem for a function whose call reaches a looped function, in every
backend, with the hypothesis link 1 discharges (`transcription_faithful_withLoops`
for a denoted function).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Transcription
open Leanto.IR.TailLoopCheck (withLoops)
open Lean (Name)

/-- Link 1 on the plain program gives it on the program with the loops. -/
theorem transcriptionFaithful_withLoops {p : Program} (gs : List Name) {f : Name} {F : LeanFn}
    (hT : TranscriptionFaithful p f F) : TranscriptionFaithful (withLoops p gs) f F := by
  intro a fuel v h
  obtain ⟨fuel', h'⟩ := Correctness.Passes.TailLoopRel.withLoops_evalCall p gs f (F.encA a) fuel v h
  exact hT a fuel' v h'

/-- **The transcription hypothesis, discharged** on the program with the loops,
for every function `G` names on a plain program that agrees with `G`. -/
theorem transcription_faithful_withLoops {U : Univ} {p : Program} {G : Fns U} (hG : GOk p G) (gs : List Name)
    {f : Name} {sem : FnSem U} (hf : G f = some sem) (fn : Ts U.M sem.ps → sem.r.T U.M) :
    TranscriptionFaithful (withLoops p gs) f (LeanFn.ofSem sem fn) :=
  transcriptionFaithful_withLoops gs (transcription_faithful hG hf fn)

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.transcription_faithful_withLoops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.transcription_faithful_withLoops
