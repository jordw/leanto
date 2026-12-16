import Correctness.EndToEnd.Common
import Correctness.Transcription.Sound

/-!
# Link 1 without the hypothesis (proofs-0.8, the chain)

`TranscriptionFaithful p f F` (Common.lean) was the chain's one named
hypothesis: the printed `f_ir` computes what the IR evaluator computes on the
plain IR. It is discharged here for every function whose transcription is a
denotation (Leanto/Denote.lean):

* `LeanFn.ofSem sem fn`: the Lean function `fn`, with `f_ir` the meaning
  `sem.fn` that `G` gives `f`, its arguments and result encoded by `encs` and
  `enc` (Correctness/Transcription/Basic.lean);
* `transcription_faithful`: on a program that agrees with `G` (`GOk`), the
  hypothesis holds for every `f` that `G` names. It is `evalCall_den`
  (Correctness/Transcription/Sound.lean), proved once for every program.

`GOk p G` is what `gen --validate` checks for a module: `G` names each function
whose transcription the kernel accepted as its body's denotation (`FnOk`,
proved by unfolding `f_ir` once), with that function's plain declaration. A
function outside `G` keeps the hypothesis.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Transcription
open Lean (Name)

/-- A Lean function `fn` whose transcription is the meaning `sem` (the printed
`f_ir`, uncurried), with the encodings of the conformance vectors. -/
def LeanFn.ofSem {U : Univ} (sem : FnSem U) (fn : Ts U.M sem.ps → sem.r.T U.M) : LeanFn where
  α := Ts U.M sem.ps
  β := sem.r.T U.M
  encA := encs U.M sem.ps
  encB := enc U.M sem.r
  fn := fn
  fnIr := sem.fn

/-- **The transcription hypothesis, discharged** for every function `G` names
on a program that agrees with `G`. -/
theorem transcription_faithful {U : Univ} {p : Program} {G : Fns U} (hG : GOk p G) {f : Name} {sem : FnSem U}
    (hf : G f = some sem) (fn : Ts U.M sem.ps → sem.r.T U.M) :
    TranscriptionFaithful p f (LeanFn.ofSem sem fn) := by
  intro a fuel v h
  exact evalCall_den hG hf a fuel h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.transcription_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.transcription_faithful
