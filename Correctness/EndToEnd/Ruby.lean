import Correctness.EndToEnd.Common
import Correctness.EndToEnd.RubyPrims
import Correctness.Target.Ruby.Check
import Leanto.EndToEnd.Ruby

/-!
# End to end for Ruby (proofs-0.8, the chain)

`ruby_end_to_end`: for a function `f` that `rbE2eOk` accepts (Leanto/EndToEnd/Ruby.lean,
the decidable check `gen` runs), whose transcription `gen --validate` proved
equal to the Lean function, and under the transcription hypothesis:

* the Ruby program's call of `f` (the semantics of its checked tree,
  `evalCallR`, run with the checked trees `rbRP`) gives exactly what the plain
  IR's evaluation gives, at every fuel: the same value, or the same fault;
* so whenever it returns a value, that value is the encoding of the Lean
  function's value on the encoded arguments;
* every function the call can reach has a checked tree; and every primitive
  those functions evaluate has its link (`RubyLink`, link 4).

The links:
1. `F.fn = F.fnIr` (premise, proved per function by `gen --validate`) and
   `TranscriptionFaithful` (hypothesis): `lean_value`.
2. The passes: not used. The trees are checked against the *plain* declarations
   (`rbCheckedOne`), so the theorem is about the plain program directly.
3. `ruby_eval_eq_ir` (Correctness/Target/Ruby/Check.lean), with `Valid` from the
   check (`valid_rbRP`): `chkFn` and `bindsOk`. The semantics binds a value as Ruby
   does and runs a conversion (`Rt.as_list`, `Rt.as_array`) as the quoted runtime
   function; `bindsOk` makes every binding the IR's (`Eval.coerce`), which the proof
   shows, so no conversion is trusted. A lambda is the IR closure it is represented
   by (`ruby_lambda_eq_ir`).
4. `RubyLink` for every primitive the reached bodies evaluate
   (Correctness/EndToEnd/RubyPrims.lean), per primitive, as stated there.

Trusted besides the hypothesis: the Ruby semantics' model (Sem.lean: values
mirror the IR's, one host form per kind; only `nil` and `false` are falsy, and
every condition is a boolean; a block's `return` is not used, a lambda's returns
from it; left-to-right evaluation; an implicit return only where a body ends and no
lambda reading a local the function assigns, which `trustOk` checks of every
counted tree; the exported wrapper passes each argument converted at its
parameter's type, `evalCallR`), the `-- model:` clauses of the runtime proofs and of RubyPrims.lean,
and the printer (Leanto/Backend/RubyAst.lean: the text `gen` writes is the tree's
printed text, the only path for a body, which tests/rb-ast parses back; a
primitive's form spells the operation its link names). The exported wrapper's
conversions between the host forms (an `Array` for a `List`, `nil` for `none`) and
the mirrored ones are outside this theorem: it is about the call of the body.
-/

namespace Correctness.EndToEnd.Ruby

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Leanto.Backend.Ruby.Ast
open Correctness.Target.Ruby
open Lean (Name)

/-- A checked tree is its declaration's. -/
theorem rbCheckedOne_spec {p : Program} {trees : Std.HashMap Name RFn} {g : Name}
    (h : rbCheckedOne p trees g = true) :
    ∃ dec rf, p.fns[g]? = some dec ∧ trees[g]? = some rf ∧ rf.name = g ∧ chkFn rf dec = true ∧
      bindsOk (progSig p) (progArgs p) rf = true := by
  unfold rbCheckedOne at h
  split at h
  · rename_i dec rf hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨dec, rf, hd, ht, h.1.1.1, h.1.1.2, h.1.2⟩
  · cases h

/-- The checked trees are `Valid` against the plain program. -/
theorem valid_rbRP (p : Program) (trees : Std.HashMap Name RFn) : Valid (rbRP p trees) p := by
  intro g rf h
  unfold rbRP at h
  split at h
  · rename_i hc
    obtain ⟨dec, rf', hd, ht, -, hchk, hbo⟩ := rbCheckedOne_spec hc
    rw [ht] at h
    cases h
    exact ⟨dec, hd, hchk, hbo⟩
  · cases h

/-- **Ruby, end to end.** -/
theorem ruby_end_to_end {p : Program} {trees : Std.HashMap Name RFn} {f : Name} {F : LeanFn}
    (hok : rbE2eOk p trees f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ rf, rbRP p trees f = some rf ∧
      (∀ a fuel, evalCallR p (rbRP p trees) rf (F.encA a) fuel = evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, evalCallR p (rbRP p trees) rf (F.encA a) fuel = .ok v → v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ rg, rbRP p trees g = some rg) ∧
      (∀ op ∈ primsOf p (reach p f), Correctness.EndToEnd.RubyLink op) := by
  simp only [rbE2eOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hf, hreach⟩, hprims⟩ := hok
  obtain ⟨dec, rf, hd, ht, hn, hchk, hbo⟩ := rbCheckedOne_spec hf
  have hrp : rbRP p trees f = some rf := by simp [rbRP, hf, ht]
  have heq : ∀ a fuel, evalCallR p (rbRP p trees) rf (F.encA a) fuel = evalCall p f (F.encA a) fuel := by
    intro a fuel
    have := ruby_eval_eq_ir (valid_rbRP p trees) (rf := rf) (dec := dec) (by rw [hn]; exact hd)
      hchk hbo (F.encA a) fuel
    rw [this, hn]
  refine ⟨rf, hrp, heq, ?_, ?_, ?_⟩
  · intro a fuel v h
    rw [heq] at h
    exact lean_value hval hT h
  · intro g hg
    obtain ⟨_, rg, _, htg, -⟩ := rbCheckedOne_spec (hreach g hg)
    exact ⟨rg, by simp [rbRP, hreach g hg, htg]⟩
  · intro op hop
    exact Correctness.EndToEnd.rubyLink_of_linked (hprims op hop)

end Correctness.EndToEnd.Ruby

/-- info: 'Correctness.EndToEnd.Ruby.ruby_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Ruby.ruby_end_to_end
