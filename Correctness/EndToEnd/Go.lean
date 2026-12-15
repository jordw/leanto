import Correctness.EndToEnd.Transcription
import Correctness.EndToEnd.GoPrims
import Correctness.Target.Go.Check
import Leanto.EndToEnd.Go

/-!
# End to end for Go (proofs-0.8, the chain)

`go_end_to_end`: for a function `f` that `goE2eOk` accepts (Leanto/EndToEnd/Go.lean,
the decidable check `gen` runs), whose transcription `gen --validate` proved
equal to the Lean function, and under the transcription hypothesis:

* the Go program's call of `f` (the semantics of its checked tree, `evalCallG`,
  run with the checked trees `goGP`) gives exactly what the plain IR's
  evaluation gives, at every fuel: the same value, or the same fault;
* so whenever it returns a value, that value is the encoding of the Lean
  function's value on the encoded arguments;
* every function the call can reach has a checked tree; and every primitive
  those functions evaluate has its runtime link (`GoLink`, link 4).

The links:
1. `F.fn = F.fnIr` (premise, proved per function by `gen --validate`) and
   `TranscriptionFaithful` (hypothesis): `lean_value`.
2. The passes: not used. The trees are checked against the *plain* declarations
   (`goCheckedOne`), so the theorem is about the plain program directly.
3. `go_eval_eq_ir` (Correctness/Target/Go/Check.lean), with `Valid` from the
   check (`valid_goGP`).
4. `GoLink` for every primitive the reached bodies evaluate
   (Correctness/EndToEnd/GoPrims.lean), per primitive, as for Rust.

Trusted besides the hypothesis: the Go semantics' model (Correctness/Target/Go/Sem.lean:
values are immutable, a function literal's value is its body with the
environment at its creation, which `capturesOk` makes true of Go's shared
captures because no captured variable is assigned), the `-- model:` host
clauses of the runtime proofs, and the printer (the text `gen` writes is the
tree's printed text; tests/go-ast parses it back with go/parser).
-/

namespace Correctness.EndToEnd.Go

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Leanto.Backend.Go.Ast
open Correctness.Target.Go
open Lean (Name)

/-- A checked tree checks against its plain declaration. -/
theorem goCheckedOne_spec {p : Program} {trees : Std.HashMap Name GFn} {g : Name}
    (h : goCheckedOne p trees g = true) :
    ∃ dec gf, p.fns[g]? = some dec ∧ trees[g]? = some gf ∧ gf.name = g ∧
      chkFn gf dec = true ∧ capturesOk dec = true := by
  unfold goCheckedOne at h
  split at h
  · rename_i dec gf hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hc⟩, hcap⟩ := h
    exact ⟨dec, gf, hd, ht, hn, hc, hcap⟩
  · cases h

/-- The checked trees are `Valid` against the plain program. -/
theorem valid_goGP (p : Program) (trees : Std.HashMap Name GFn) : Valid (goGP p trees) p := by
  intro g gf h
  unfold goGP at h
  split at h
  · rename_i hc
    obtain ⟨dec, gf', hd, ht, -, hchk, -⟩ := goCheckedOne_spec hc
    rw [ht] at h
    cases h
    exact ⟨dec, hd, hchk⟩
  · cases h

/-- **Go, end to end.** -/
theorem go_end_to_end {p : Program} {trees : Std.HashMap Name GFn} {f : Name} {F : LeanFn}
    (hok : goE2eOk p trees f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ gf, goGP p trees f = some gf ∧
      (∀ a fuel, evalCallG p (goGP p trees) gf (F.encA a) fuel = evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, evalCallG p (goGP p trees) gf (F.encA a) fuel = .ok v → v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ gg, goGP p trees g = some gg) ∧
      (∀ op ∈ primsOf p (reach p f), GoLink op) := by
  simp only [goE2eOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hf, hreach⟩, hprims⟩ := hok
  obtain ⟨dec, gf, hd, ht, hn, hchk, -⟩ := goCheckedOne_spec hf
  have hgp : goGP p trees f = some gf := by simp [goGP, hf, ht]
  have heq : ∀ a fuel, evalCallG p (goGP p trees) gf (F.encA a) fuel = evalCall p f (F.encA a) fuel := by
    intro a fuel
    have := go_eval_eq_ir (valid_goGP p trees) (gf := gf) (dec := dec) (by rw [hn]; exact hd)
      hchk (F.encA a) fuel
    rw [this, hn]
  refine ⟨gf, hgp, heq, ?_, ?_, ?_⟩
  · intro a fuel v h
    rw [heq] at h
    exact lean_value hval hT h
  · intro g hg
    obtain ⟨_, gg, _, htg, _⟩ := goCheckedOne_spec (hreach g hg)
    exact ⟨gg, by simp [goGP, hreach g hg, htg]⟩
  · intro op hop
    exact goLink_of_linked (hprims op hop)

/-- **Go, end to end, with no hypothesis** for a function whose transcription
is a denotation (as `rust_end_to_end_den`, Correctness/EndToEnd/Rust.lean). -/
theorem go_end_to_end_den {p : Program} {trees : Std.HashMap Name GFn} {f : Name}
    {U : Leanto.Denote.Univ} {G : Leanto.Denote.Fns U} {sem : Leanto.Denote.FnSem U} (hok : goE2eOk p trees f = true)
    (hG : Correctness.Transcription.GOk p G) (hf : G f = some sem)
    {fn : Leanto.Denote.Ts U.M sem.ps → sem.r.T U.M} (hval : fn = sem.fn) :
    ∃ gf, goGP p trees f = some gf ∧
      (∀ a fuel, evalCallG p (goGP p trees) gf (Correctness.Transcription.encs U.M sem.ps a) fuel =
        evalCall p f (Correctness.Transcription.encs U.M sem.ps a) fuel) ∧
      (∀ a fuel v, evalCallG p (goGP p trees) gf (Correctness.Transcription.encs U.M sem.ps a) fuel = .ok v →
        v = Correctness.Transcription.enc U.M sem.r (fn a)) ∧
      (∀ g ∈ reach p f, ∃ gg, goGP p trees g = some gg) ∧
      (∀ op ∈ primsOf p (reach p f), GoLink op) :=
  go_end_to_end (F := LeanFn.ofSem sem fn) hok hval (transcription_faithful hG hf fn)

end Correctness.EndToEnd.Go

/-- info: 'Correctness.EndToEnd.Go.go_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Go.go_end_to_end

/-- info: 'Correctness.EndToEnd.Go.go_end_to_end_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Go.go_end_to_end_den
