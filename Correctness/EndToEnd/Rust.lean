import Correctness.EndToEnd.Transcription
import Correctness.EndToEnd.RustPrims
import Correctness.Target.Rust.Check
import Leanto.EndToEnd.Rust

/-!
# End to end for Rust (proofs-0.8, the chain)

`rust_end_to_end`: for a function `f` that `rsE2eOk` accepts (Leanto/EndToEnd/Rust.lean,
the decidable check `gen` runs), whose transcription `gen --validate` proved
equal to the Lean function, and under the transcription hypothesis:

* the Rust program's call of `f` (the semantics of its checked tree,
  `evalCallR`, run with the checked trees `rsRP`) gives exactly what the plain
  IR's evaluation gives, at every fuel: the same value, or the same fault;
* so whenever it returns a value, that value is the encoding of the Lean
  function's value on the encoded arguments;
* every function the call can reach has a checked tree (none is printed by the
  older, unproved path); and every primitive those functions evaluate has its
  runtime link (`RustLink`, link 4).

The links:
1. `F.fn = F.fnIr` (premise, proved per function by `gen --validate`) and
   `TranscriptionFaithful` (hypothesis): `lean_value`.
2. The passes: not used. The trees are checked against the *plain* declarations
   (`rsCheckedOne`), so the theorem is about the plain program directly.
3. `rust_eval_eq_ir` (Correctness/Target/Rust/Check.lean), with `Valid` from the
   check (`valid_rsRP`).
4. `RustLink` for every primitive the reached bodies evaluate
   (Correctness/EndToEnd/RustPrims.lean). The semantics evaluates a primitive
   with `evalPrim`; `RustLink op` says the runtime function returns the same
   value. Replacing `evalPrim` by the runtime functions inside the semantics
   (a runtime-level Rust semantics) is not done here: the link is per
   primitive, as stated.

Trusted besides the hypothesis: the Rust semantics' model (values immutable, a
clone, borrow or move denotes its value, rustc's borrow checker), the
`-- model:` host clauses of the runtime proofs, and the printer (the text `gen`
writes is the tree's printed text: the backend keeps a tree only then). No
`ProbeZero`: links 3 and 4 need no fuel monotonicity.
-/

namespace Correctness.EndToEnd.Rust

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Leanto.Backend.Rust.Ast
open Correctness.Target.Rust
open Lean (Name)

/-- A checked tree is its declaration, with no ownership annotation to erase. -/
theorem rsCheckedOne_spec {p : Program} {trees : Std.HashMap Name RFn} {g : Name}
    (h : rsCheckedOne p trees g = true) :
    ∃ dec rf, p.fns[g]? = some dec ∧ trees[g]? = some rf ∧ rf.name = g ∧
      chkFn rf dec = true ∧ eraseB dec.body = dec.body := by
  unfold rsCheckedOne at h
  split at h
  · rename_i dec rf hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hc⟩, hb⟩ := h
    refine ⟨dec, rf, hd, ht, hn, hc, ?_⟩
    have h1 := chkB_toIR rf.body dec.body hb
    have hc' := hc
    simp only [chkFn, Bool.and_eq_true] at hc'
    have h2 := chkB_toIR rf.body (eraseB dec.body) hc'.2
    rw [← h2]; exact h1
  · cases h

/-- The checked trees are `Valid` against the plain program. -/
theorem valid_rsRP (p : Program) (trees : Std.HashMap Name RFn) : Valid (rsRP p trees) p := by
  intro g rf h
  unfold rsRP at h
  split at h
  · rename_i hc
    obtain ⟨dec, rf', hd, ht, -, hchk, hkf⟩ := rsCheckedOne_spec hc
    rw [ht] at h
    cases h
    exact ⟨dec, hd, hchk, hkf⟩
  · cases h

/-- **Rust, end to end.** -/
theorem rust_end_to_end {p : Program} {trees : Std.HashMap Name RFn} {f : Name} {F : LeanFn}
    (hok : rsE2eOk p trees f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ rf, rsRP p trees f = some rf ∧
      (∀ a fuel, evalCallR p (rsRP p trees) rf (F.encA a) fuel = evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, evalCallR p (rsRP p trees) rf (F.encA a) fuel = .ok v → v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ rg, rsRP p trees g = some rg) ∧
      (∀ op ∈ primsOf p (reach p f), RustLink op) := by
  simp only [rsE2eOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hf, hreach⟩, hprims⟩ := hok
  obtain ⟨dec, rf, hd, ht, hn, hchk, hkf⟩ := rsCheckedOne_spec hf
  have hrp : rsRP p trees f = some rf := by simp [rsRP, hf, ht]
  have heq : ∀ a fuel, evalCallR p (rsRP p trees) rf (F.encA a) fuel = evalCall p f (F.encA a) fuel := by
    intro a fuel
    have := rust_eval_eq_ir (valid_rsRP p trees) (rf := rf) (dec := dec) (by rw [hn]; exact hd)
      hchk hkf (F.encA a) fuel
    rw [this, hn]
  refine ⟨rf, hrp, heq, ?_, ?_, ?_⟩
  · intro a fuel v h
    rw [heq] at h
    exact lean_value hval hT h
  · intro g hg
    obtain ⟨_, rg, _, htg, _⟩ := rsCheckedOne_spec (hreach g hg)
    exact ⟨rg, by simp [rsRP, hreach g hg, htg]⟩
  · intro op hop
    exact rustLink_of_linked (hprims op hop)

/-- **Rust, end to end, with no hypothesis** for a function whose transcription
is a denotation (as `ts_end_to_end_den`). -/
theorem rust_end_to_end_den {p : Program} {trees : Std.HashMap Name RFn} {f : Name}
    {U : Leanto.Denote.Univ} {G : Leanto.Denote.Fns U} {sem : Leanto.Denote.FnSem U} (hok : rsE2eOk p trees f = true)
    (hG : Correctness.Transcription.GOk p G) (hf : G f = some sem)
    {fn : Leanto.Denote.Ts U.M sem.ps → sem.r.T U.M} (hval : fn = sem.fn) :
    ∃ rf, rsRP p trees f = some rf ∧
      (∀ a fuel, evalCallR p (rsRP p trees) rf (Correctness.Transcription.encs U.M sem.ps a) fuel =
        evalCall p f (Correctness.Transcription.encs U.M sem.ps a) fuel) ∧
      (∀ a fuel v, evalCallR p (rsRP p trees) rf (Correctness.Transcription.encs U.M sem.ps a) fuel = .ok v →
        v = Correctness.Transcription.enc U.M sem.r (fn a)) ∧
      (∀ g ∈ reach p f, ∃ rg, rsRP p trees g = some rg) ∧
      (∀ op ∈ primsOf p (reach p f), RustLink op) :=
  rust_end_to_end (F := LeanFn.ofSem sem fn) hok hval (transcription_faithful hG hf fn)

end Correctness.EndToEnd.Rust

/-- info: 'Correctness.EndToEnd.Rust.rust_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Rust.rust_end_to_end

/-- info: 'Correctness.EndToEnd.Rust.rust_end_to_end_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Rust.rust_end_to_end_den
