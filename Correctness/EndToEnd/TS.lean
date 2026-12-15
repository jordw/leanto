import Correctness.EndToEnd.Transcription
import Correctness.Target.TS.Check
import Leanto.EndToEnd.TS

/-!
# End to end for TypeScript (proofs-0.8, the chain)

`ts_end_to_end`: for a function `f` that `tsE2eOk` accepts (Leanto/EndToEnd/TS.lean,
the decidable check `gen` runs), whose transcription `gen --validate` proved
equal to the Lean function, and under the transcription hypothesis: on host
arguments that represent the encoded Lean arguments, whenever the plain IR's
evaluation of `f` returns (within some fuel), the TypeScript program returns
(within some depth) a host value that represents the Lean function's value.

The links:
1. `F.fn = F.fnIr` (premise, proved per function by `gen --validate`) and
   `TranscriptionFaithful` (hypothesis): `lean_value`.
2. The passes between the plain IR and the backend's IR: not used. `tsE2eOk`
   checks every tree against the *plain* declaration, so the theorem is about
   the plain program directly; a function a pass changed fails the check.
3. `ts_call_rep` (Correctness/Target/TS/Check.lean), with `K.Checked` from
   `tsE2eOk` (`checked_of_tsE2eOk`).
4. Inside link 3: the semantics (Correctness/Target/TS/Sem.lean) evaluates a
   runtime call as the function Correctness/Runtime/TS*.lean transcribes and
   proves; an unmodelled runtime function is a fault, outside the theorem.

Trusted besides the hypothesis: the `-- model:` clauses of the TS semantics;
the printer (the text `gen` writes is the tree's printed text: `tsE2eOk` is
computed over the trees whose text equals the old printer's, verdict `tree`);
the entry point's `try`/`catch` around the body (`rt.tooDeep`), which changes
nothing when the body returns; the argument checks on entry, which pass on
represented arguments. No `ProbeZero`: link 3 needs no fuel monotonicity.
-/

namespace Correctness.EndToEnd.TS

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Check
open Correctness.Target.TS
open Lean (Name)

/-- What `tsE2eOk` checks is link 3's premise: the set of checked trees is
`K.Checked` against the plain program, and `f` is in it. -/
theorem checked_of_tsE2eOk {ty : Types} {trees : Std.HashMap Name TFn} {p : Program} {f : Name}
    (h : tsE2eOk ty trees p f = true) :
    K.Checked ty ⟨trees⟩ p (fun g => (tsOkSet ty trees p).contains g) (tsSig p) ∧
      (tsOkSet ty trees p).contains f = true := by
  simp only [tsE2eOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hf, hall⟩ := h
  refine ⟨?_, hf⟩
  intro g hg
  have hc := hall g (by simpa using hg)
  unfold tsCheckedOne at hc
  split at hc
  · rename_i dec tf hd ht
    exact ⟨dec, tf, hd, ht, by simp [tsSig, hd], hc⟩
  · cases hc

/-- **TypeScript, end to end.** -/
theorem ts_end_to_end {ty : Types} {trees : Std.HashMap Name TFn} {p : Program} {f : Name}
    {F : LeanFn} (hok : tsE2eOk ty trees p f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F)
    {dec : FnDecl} (hdec : p.fns[f]? = some dec)
    (a : F.α) {targs : List TVal} (hr : K.RepKL ty (K.sigKinds dec) (F.encA a) targs)
    {fuel : Nat} {v : Val} (hrun : evalCall p f (F.encA a) fuel = .ok v) :
    ∃ n tv, tsCall ⟨trees⟩ n f targs = some tv ∧ Rep ty (F.encB (F.fn a)) tv := by
  obtain ⟨hS, hf⟩ := checked_of_tsE2eOk hok
  obtain ⟨n, tv, hc, hrep⟩ := ts_call_rep hS hf hdec hr hrun
  rw [← lean_value hval hT hrun]
  exact ⟨n, tv, hc, hrep⟩

/-- **TypeScript, end to end, with no hypothesis** for a function whose
transcription is a denotation: `G` gives `f` the meaning `sem` (its `f_ir`),
the program agrees with `G` (`GOk`, checked by `gen --validate`), and `fn`
(the Lean function, uncurried) is `f_ir` (`gen --validate`'s `f = f_ir`). -/
theorem ts_end_to_end_den {ty : Types} {trees : Std.HashMap Name TFn} {p : Program} {f : Name}
    {U : Leanto.Denote.Univ} {G : Leanto.Denote.Fns U} {sem : Leanto.Denote.FnSem U} (hok : tsE2eOk ty trees p f = true)
    (hG : Correctness.Transcription.GOk p G) (hf : G f = some sem)
    {fn : Leanto.Denote.Ts U.M sem.ps → sem.r.T U.M} (hval : fn = sem.fn)
    {dec : FnDecl} (hdec : p.fns[f]? = some dec)
    (a : Leanto.Denote.Ts U.M sem.ps) {targs : List TVal}
    (hr : K.RepKL ty (K.sigKinds dec) (Correctness.Transcription.encs U.M sem.ps a) targs)
    {fuel : Nat} {v : Val} (hrun : evalCall p f (Correctness.Transcription.encs U.M sem.ps a) fuel = .ok v) :
    ∃ n tv, tsCall ⟨trees⟩ n f targs = some tv ∧
      Rep ty (Correctness.Transcription.enc U.M sem.r (fn a)) tv :=
  ts_end_to_end (F := LeanFn.ofSem sem fn) hok hval (transcription_faithful hG hf fn) hdec a hr hrun

end Correctness.EndToEnd.TS

/-- info: 'Correctness.EndToEnd.TS.ts_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.TS.ts_end_to_end

/-- info: 'Correctness.EndToEnd.TS.ts_end_to_end_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.TS.ts_end_to_end_den
