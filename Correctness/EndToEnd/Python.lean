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
open Correctness.Target.Rust (FA)
open Lean (Name)

/-- A checked tree checks against its plain declaration. -/
theorem pyCheckedOne_spec {p : Program} {trees : Std.HashMap Name PFn} {S : Std.HashSet Name} {g : Name}
    (h : pyCheckedOne p trees S g = true) :
    ∃ dec pf, p.fns[g]? = some dec ∧ trees[g]? = some pf ∧ pf.name = g ∧
      chkFn (pySig p S) pf dec = true ∧ capturesOk pf dec = true := by
  unfold pyCheckedOne at h
  split at h
  · rename_i dec pf hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hc⟩, hcap⟩ := h
    exact ⟨dec, pf, hd, ht, hn, hc, hcap⟩
  · cases h

theorem okSet_checked {p : Program} {trees : Std.HashMap Name PFn} {S : Std.HashSet Name}
    (hS : pyOkSetValid p trees S = true) {g : Name} (hg : S.contains g = true) : pyCheckedOne p trees S g = true := by
  unfold pyOkSetValid at hS
  rw [List.all_eq_true] at hS
  exact hS g (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hg))

/-- The set's trees are `Valid` against the plain program, with the set's signatures. -/
theorem valid_pyGP {p : Program} {trees : Std.HashMap Name PFn} {S : Std.HashSet Name}
    (hS : pyOkSetValid p trees S = true) : Valid (pyGP trees S) p (pySig p S) := by
  refine ⟨fun g pf h => ?_, fun g ts r h => ?_⟩
  · unfold pyGP at h
    split at h
    · rename_i hc
      obtain ⟨dec, pf', hd, ht, -, hchk, -⟩ := pyCheckedOne_spec (okSet_checked hS hc)
      rw [ht] at h
      cases h
      exact ⟨dec, hd, hchk⟩
    · cases h
  · unfold pySig at h
    split at h
    · rename_i hc
      obtain ⟨dec, pf, hd, ht, -, -, -⟩ := pyCheckedOne_spec (okSet_checked hS hc)
      refine ⟨pf, dec, by simp [pyGP, hc, ht], hd, ?_⟩
      simp only [sigsOf, hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact h
    · cases h

/-- **Python, end to end.** On arguments whose every list or array parameter gets a
list or an array (as the encoding of a Lean value does), converted to their types as
the exported function's wrapper does: the checked Python means what the IR means, which
is the Lean function's value; every function a call reaches has its checked tree; every
primitive evaluated is linked to its Python spelling (`PyLink`); and every list/array
conversion the printer writes at a binding computes `Eval.coerce` on either form
(`PyCoerceSpelled`). -/
theorem py_end_to_end {p : Program} {trees : Std.HashMap Name PFn} {S : Std.HashSet Name} {f : Name}
    {F : LeanFn} (hS : pyOkSetValid p trees S = true) (hok : pyE2eOk p S f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ pf dec, pyGP trees S f = some pf ∧ p.fns[f]? = some dec ∧
      (∀ a fuel, FA (fun (t : Ty) v => KV (coerceKind t) v) (dec.params.map (·.2)) (F.encA a) →
        evalCallP p (pyGP trees S) pf (List.zipWith coerce (dec.params.map (·.2)) (F.encA a)) fuel =
          evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, FA (fun (t : Ty) v => KV (coerceKind t) v) (dec.params.map (·.2)) (F.encA a) →
        evalCallP p (pyGP trees S) pf (List.zipWith coerce (dec.params.map (·.2)) (F.encA a)) fuel = .ok v →
          v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ pg, pyGP trees S g = some pg) ∧
      (∀ op ∈ primsOf p (reach p f), PyLink op) ∧ PyCoerceSpelled := by
  simp only [pyE2eOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hf, hreach⟩, hprims⟩ := hok
  obtain ⟨dec, pf, hd, ht, hn, hchk, -⟩ := pyCheckedOne_spec (okSet_checked hS hf)
  have hgp : pyGP trees S f = some pf := by simp [pyGP, hf, ht]
  have heq : ∀ a fuel, FA (fun (t : Ty) v => KV (coerceKind t) v) (dec.params.map (·.2)) (F.encA a) →
      evalCallP p (pyGP trees S) pf (List.zipWith coerce (dec.params.map (·.2)) (F.encA a)) fuel =
        evalCall p f (F.encA a) fuel := by
    intro a fuel hl
    have := py_eval_eq_ir_conv (valid_pyGP hS) (pf := pf) (dec := dec) (by rw [hn]; exact hd)
      hchk (F.encA a) hl fuel
    rw [this, hn]
  refine ⟨pf, dec, hgp, hd, heq, ?_, ?_, ?_, pyCoerceLink⟩
  · intro a fuel v hl h
    rw [heq a fuel hl] at h
    exact lean_value hval hT h
  · intro g hg
    obtain ⟨_, pg, _, htg, _⟩ := pyCheckedOne_spec (okSet_checked hS (hreach g hg))
    exact ⟨pg, by simp [pyGP, hreach g hg, htg]⟩
  · intro op hop
    exact pyLink_of_linked (hprims op hop)

/-- The encoding of a Lean value at a parameter of a list or an array type is a list or an
array: what `py_end_to_end` asks of its arguments. -/
theorem enc_seq {M : Leanto.Denote.TyMap} {t : Ty} {u : Leanto.Denote.STy} (hu : Leanto.Denote.ofTy t = some u)
    (x : u.T M) : KV (coerceKind t) (Leanto.Denote.enc M u x) := by
  cases t <;> simp only [coerceKind, KV] <;> first
    | trivial
    | (simp only [Leanto.Denote.ofTy] at hu
       obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.mp hu
       first
         | exact .inr (.inl ⟨_, rfl⟩)
         | exact .inr (.inr ⟨_, rfl⟩))

theorem encs_seq {M : Leanto.Denote.TyMap} : ∀ (params : List (String × Ty)) (Γ : List (String × Leanto.Denote.STy)),
    Leanto.Denote.ofParams params = some Γ → ∀ (a : Leanto.Denote.Ts M (Γ.map Prod.snd)),
      FA (fun (t : Ty) v => KV (coerceKind t) v) (params.map (·.2))
        (Leanto.Denote.encs M (Γ.map Prod.snd) a)
  | [], Γ, h, a => by
    simp only [Leanto.Denote.ofParams, Option.some.injEq] at h
    subst h
    exact .nil
  | (n, t) :: ps, Γ, h, a => by
    simp only [Leanto.Denote.ofParams] at h
    split at h
    · rename_i u us hu hus
      simp only [Option.some.injEq] at h
      subst h
      exact .cons (enc_seq hu a.1) (encs_seq ps us hus a.2)
    · cases h

theorem encs_seq' {M : Leanto.Denote.TyMap} (params : List (String × Ty)) (Γ : List (String × Leanto.Denote.STy))
    (hΓ : Leanto.Denote.ofParams params = some Γ) :
    ∀ (ps : List Leanto.Denote.STy), Γ.map Prod.snd = ps → ∀ (a : Leanto.Denote.Ts M ps),
      FA (fun (t : Ty) v => KV (coerceKind t) v) (params.map (·.2)) (Leanto.Denote.encs M ps a) := by
  intro ps h a
  subst h
  exact encs_seq params Γ hΓ a

/-- **Python, end to end, with no hypothesis** for a function whose transcription
is a denotation (as `go_end_to_end_den`, Correctness/EndToEnd/Go.lean): the encoded
arguments meet the premise on lists and arrays (`encs_seq`). -/
theorem py_end_to_end_den {p : Program} {trees : Std.HashMap Name PFn} {S : Std.HashSet Name} {f : Name}
    {U : Leanto.Denote.Univ} {G : Leanto.Denote.Fns U} {sem : Leanto.Denote.FnSem U}
    (hS : pyOkSetValid p trees S = true) (hok : pyE2eOk p S f = true)
    (hG : Correctness.Transcription.GOk p G) (hf : G f = some sem)
    {fn : Leanto.Denote.Ts U.M sem.ps → sem.r.T U.M} (hval : fn = sem.fn) :
    ∃ pf dec, pyGP trees S f = some pf ∧ p.fns[f]? = some dec ∧
      (∀ a fuel,
        evalCallP p (pyGP trees S) pf
            (List.zipWith coerce (dec.params.map (·.2)) (Leanto.Denote.encs U.M sem.ps a)) fuel =
          evalCall p f (Leanto.Denote.encs U.M sem.ps a) fuel) ∧
      (∀ a fuel v,
        evalCallP p (pyGP trees S) pf
            (List.zipWith coerce (dec.params.map (·.2)) (Leanto.Denote.encs U.M sem.ps a)) fuel = .ok v →
          v = Leanto.Denote.enc U.M sem.r (fn a)) ∧
      (∀ g ∈ reach p f, ∃ pg, pyGP trees S g = some pg) ∧
      (∀ op ∈ primsOf p (reach p f), PyLink op) ∧ PyCoerceSpelled := by
  obtain ⟨pf, dec, hgp, hd, heq, hv, hr, hl, hc⟩ :=
    py_end_to_end (F := LeanFn.ofSem sem fn) hS hok hval (transcription_faithful hG hf fn)
  -- the parameters' covered types are `sem.ps`
  have hpar : ∀ a, FA (fun (t : Ty) v => KV (coerceKind t) v) (dec.params.map (·.2))
      (Leanto.Denote.encs U.M sem.ps a) := by
    obtain ⟨-, hG⟩ := hG
    obtain ⟨dec', hd', G', -, g, hden, -⟩ := hG f sem hf
    rw [hd] at hd'
    cases hd'
    unfold Leanto.Denote.denFn at hden
    split at hden
    · cases hden
    · rename_i Γ hΓ
      split at hden
      · rename_i hps
        intro a
        exact encs_seq' dec.params Γ hΓ sem.ps hps a
      · cases hden
  exact ⟨pf, dec, hgp, hd, fun a fuel => heq a fuel (hpar a),
    fun a fuel v h => hv a fuel v (hpar a) h, hr, hl, hc⟩

end Correctness.EndToEnd.Py

/-- info: 'Correctness.EndToEnd.Py.py_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.py_end_to_end

/-- info: 'Correctness.EndToEnd.Py.py_end_to_end_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.py_end_to_end_den
