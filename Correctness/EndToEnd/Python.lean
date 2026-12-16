import Correctness.EndToEnd.Transcription
import Correctness.EndToEnd.PyPrims
import Correctness.Target.Py.Check
import Leanto.EndToEnd.Python

/-!
# End to end for Python (proofs-0.8, the chain)

`py_end_to_end`: for a function `f` that `pyE2eOk` accepts (Leanto/EndToEnd/Python.lean,
the decidable check `gen` runs), whose transcription `gen --validate` proved
equal to the Lean function, and under the transcription hypothesis:

* the Python program's call of `f` (the semantics of its checked tree,
  `evalCallP`, run with the checked trees `pyGP`), on the encoded arguments
  converted to the parameters' types (what the exported function's wrapper
  does), gives exactly what the plain IR's evaluation gives, at every fuel: the
  same value, or the same fault;
* so whenever it returns a value, that value is the encoding of the Lean
  function's value on the encoded arguments;
* every function the call can reach has a checked tree; and every primitive
  those functions evaluate has its link (`PyLink`, link 4).

The links:
1. `F.fn = F.fnIr` (premise, proved per function by `gen --validate`) and
   `TranscriptionFaithful` (hypothesis): `lean_value`.
2. The passes: not used. The trees are checked against the *plain* declarations
   (`pyCheckedOne`), so the theorem is about the plain program directly.
3. `py_eval_eq_ir_conv` (Correctness/Target/Py/Check.lean), with `Valid` from
   the check (`valid_pyGP`).
4. `PyLink` for every primitive the reached bodies evaluate
   (Correctness/EndToEnd/PyPrims.lean).

Trusted besides the hypothesis: the Python semantics' model
(Correctness/Target/Py/Sem.lean: a value is the IR value it represents,
binding converts nothing, a closure's value is its body with the environment at
its creation, which `capturesOk` makes true of Python's late-binding closures),
the `-- model:` clauses of the links, and the printer (the text `gen` writes is
the tree's printed text; tests/py-ast parses it back with Python's `ast`).
-/

namespace Correctness.EndToEnd.Py

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Leanto.Backend.Python.Ast
open Correctness.Target.Py
open Lean (Name)

/-- A checked tree checks against its plain declaration. -/
theorem pyCheckedOne_spec {p : Program} {trees : Std.HashMap Name PFn} {g : Name}
    (h : pyCheckedOne p trees g = true) :
    ∃ dec pf, p.fns[g]? = some dec ∧ trees[g]? = some pf ∧ pf.name = g ∧
      chkFn (sigsOf p.fns) pf dec = true ∧ capturesOk pf dec = true := by
  unfold pyCheckedOne at h
  split at h
  · rename_i dec pf hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hc⟩, hcap⟩ := h
    exact ⟨dec, pf, hd, ht, hn, hc, hcap⟩
  · cases h

/-- The checked trees are `Valid` against the plain program. -/
theorem valid_pyGP (p : Program) (trees : Std.HashMap Name PFn) : Valid (pyGP p trees) p := by
  intro g pf h
  unfold pyGP at h
  split at h
  · rename_i hc
    obtain ⟨dec, pf', hd, ht, -, hchk, -⟩ := pyCheckedOne_spec hc
    rw [ht] at h
    cases h
    exact ⟨dec, hd, hchk⟩
  · cases h

/-- **Python, end to end.** -/
theorem py_end_to_end {p : Program} {trees : Std.HashMap Name PFn} {f : Name} {F : LeanFn}
    (hok : pyE2eOk p trees f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ pf dec, pyGP p trees f = some pf ∧ p.fns[f]? = some dec ∧
      (∀ a fuel, dec.params.length = (F.encA a).length →
        evalCallP p (pyGP p trees) pf (List.zipWith coerce (dec.params.map (·.2)) (F.encA a)) fuel =
          evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, dec.params.length = (F.encA a).length →
        evalCallP p (pyGP p trees) pf (List.zipWith coerce (dec.params.map (·.2)) (F.encA a)) fuel = .ok v →
          v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ pg, pyGP p trees g = some pg) ∧
      (∀ op ∈ primsOf p (reach p f), PyLink op) := by
  simp only [pyE2eOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hf, hreach⟩, hprims⟩ := hok
  obtain ⟨dec, pf, hd, ht, hn, hchk, -⟩ := pyCheckedOne_spec hf
  have hgp : pyGP p trees f = some pf := by simp [pyGP, hf, ht]
  have heq : ∀ a fuel, dec.params.length = (F.encA a).length →
      evalCallP p (pyGP p trees) pf (List.zipWith coerce (dec.params.map (·.2)) (F.encA a)) fuel =
        evalCall p f (F.encA a) fuel := by
    intro a fuel hl
    have := py_eval_eq_ir_conv (valid_pyGP p trees) (pf := pf) (dec := dec) (by rw [hn]; exact hd)
      hchk (F.encA a) hl fuel
    rw [this, hn]
  refine ⟨pf, dec, hgp, hd, heq, ?_, ?_, ?_⟩
  · intro a fuel v hl h
    rw [heq a fuel hl] at h
    exact lean_value hval hT h
  · intro g hg
    obtain ⟨_, pg, _, htg, _⟩ := pyCheckedOne_spec (hreach g hg)
    exact ⟨pg, by simp [pyGP, hreach g hg, htg]⟩
  · intro op hop
    exact pyLink_of_linked (hprims op hop)

/-- **Python, end to end, with no hypothesis** for a function whose transcription
is a denotation (as `go_end_to_end_den`, Correctness/EndToEnd/Go.lean). -/
theorem py_end_to_end_den {p : Program} {trees : Std.HashMap Name PFn} {f : Name}
    {G : Leanto.Denote.Fns} {sem : Leanto.Denote.FnSem} (hok : pyE2eOk p trees f = true)
    (hG : Correctness.Transcription.GOk p G) (hf : G f = some sem)
    {fn : Leanto.Denote.Ts sem.ps → sem.r.T} (hval : fn = sem.fn) :
    ∃ pf dec, pyGP p trees f = some pf ∧ p.fns[f]? = some dec ∧
      (∀ a fuel, dec.params.length = (Correctness.Transcription.encs sem.ps a).length →
        evalCallP p (pyGP p trees) pf
            (List.zipWith coerce (dec.params.map (·.2)) (Correctness.Transcription.encs sem.ps a)) fuel =
          evalCall p f (Correctness.Transcription.encs sem.ps a) fuel) ∧
      (∀ a fuel v, dec.params.length = (Correctness.Transcription.encs sem.ps a).length →
        evalCallP p (pyGP p trees) pf
            (List.zipWith coerce (dec.params.map (·.2)) (Correctness.Transcription.encs sem.ps a)) fuel = .ok v →
          v = Correctness.Transcription.enc sem.r (fn a)) ∧
      (∀ g ∈ reach p f, ∃ pg, pyGP p trees g = some pg) ∧
      (∀ op ∈ primsOf p (reach p f), PyLink op) :=
  py_end_to_end (F := LeanFn.ofSem sem fn) hok hval (transcription_faithful hG hf fn)

end Correctness.EndToEnd.Py

/-- info: 'Correctness.EndToEnd.Py.py_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.py_end_to_end

/-- info: 'Correctness.EndToEnd.Py.py_end_to_end_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.py_end_to_end_den
