import Correctness.EndToEnd.Common
import Correctness.EndToEnd.JavaPrims
import Correctness.Target.Java.Check
import Leanto.EndToEnd.Java

/-!
# End to end for Java (proofs-0.8, the chain)

`java_end_to_end`: for a function `f` that `jvE2eOk` accepts (Leanto/EndToEnd/Java.lean,
the decidable check `gen` runs), whose transcription `gen --validate` proved
equal to the Lean function, and under the transcription hypothesis:

* the Java program's call of `f` (the semantics of its checked tree,
  `evalCallJ`, run with the checked trees `jvRP`) gives exactly what the plain
  IR's evaluation gives, at every fuel: the same value, or the same fault;
* so whenever it returns a value, that value is the encoding of the Lean
  function's value on the encoded arguments;
* every function the call can reach has a checked tree; and every primitive
  those functions evaluate has its runtime link (`JavaLink`, link 4).

The links:
1. `F.fn = F.fnIr` (premise, proved per function by `gen --validate`) and
   `TranscriptionFaithful` (hypothesis): `lean_value`.
2. The passes: not used. The trees are checked against the *plain* declarations
   (`jvCheckedOne`), so the theorem is about the plain program directly.
3. `java_eval_eq_ir` (Correctness/Target/Java/Check.lean), with `Valid` from the
   check (`valid_jvRP`).
4. `JavaLink` for every primitive the reached bodies evaluate
   (Correctness/EndToEnd/JavaPrims.lean), per primitive, as stated there.

Trusted besides the hypothesis: the Java semantics' model (Sem.lean: values
immutable, left-to-right evaluation, a cast or a copy into a fresh local
denotes its value), the `-- model:` clauses of the runtime proofs and of
JavaPrims.lean, and the printer (Leanto/Backend/JavaAst.lean: the text `gen`
writes is the tree's printed text, the only path for a body; a primitive's
template spells the operation its link names). An exported function whose
arguments are checked (`f` and its body `f.unchecked`) is proved for its body,
on arguments the checks accept: the encoded arguments of a Lean value.
-/

namespace Correctness.EndToEnd.Java

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Leanto.Backend.Java.Ast
open Correctness.Target.Java
open Lean (Name)

/-- A checked tree is its declaration's. -/
theorem jvCheckedOne_spec {p : Program} {trees : Std.HashMap Name JFn} {g : Name}
    (h : jvCheckedOne p trees g = true) :
    ∃ dec jf, p.fns[g]? = some dec ∧ trees[g]? = some jf ∧ jf.name = g ∧ chkFn jf dec = true := by
  unfold jvCheckedOne at h
  split at h
  · rename_i dec jf hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨dec, jf, hd, ht, h.1, h.2⟩
  · cases h

/-- The checked trees are `Valid` against the plain program. -/
theorem valid_jvRP (p : Program) (trees : Std.HashMap Name JFn) : Valid (jvRP p trees) p := by
  intro g jf h
  unfold jvRP at h
  split at h
  · rename_i hc
    obtain ⟨dec, jf', hd, ht, -, hchk⟩ := jvCheckedOne_spec hc
    rw [ht] at h
    cases h
    exact ⟨dec, hd, hchk⟩
  · cases h

/-- **Java, end to end.** -/
theorem java_end_to_end {p : Program} {trees : Std.HashMap Name JFn} {f : Name} {F : LeanFn}
    (hok : jvE2eOk p trees f = true)
    (hval : F.fn = F.fnIr) (hT : TranscriptionFaithful p f F) :
    ∃ jf, jvRP p trees f = some jf ∧
      (∀ a fuel, evalCallJ p (jvRP p trees) jf (F.encA a) fuel = evalCall p f (F.encA a) fuel) ∧
      (∀ a fuel v, evalCallJ p (jvRP p trees) jf (F.encA a) fuel = .ok v → v = F.encB (F.fn a)) ∧
      (∀ g ∈ reach p f, ∃ jg, jvRP p trees g = some jg) ∧
      (∀ op ∈ primsOf p (reach p f), JavaLink op) := by
  simp only [jvE2eOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hf, hreach⟩, hprims⟩ := hok
  obtain ⟨dec, jf, hd, ht, hn, hchk⟩ := jvCheckedOne_spec hf
  have hrp : jvRP p trees f = some jf := by simp [jvRP, hf, ht]
  have heq : ∀ a fuel, evalCallJ p (jvRP p trees) jf (F.encA a) fuel = evalCall p f (F.encA a) fuel := by
    intro a fuel
    have := java_eval_eq_ir (valid_jvRP p trees) (jf := jf) (dec := dec) (by rw [hn]; exact hd)
      hchk (F.encA a) fuel
    rw [this, hn]
  refine ⟨jf, hrp, heq, ?_, ?_, ?_⟩
  · intro a fuel v h
    rw [heq] at h
    exact lean_value hval hT h
  · intro g hg
    obtain ⟨_, jg, _, htg, _⟩ := jvCheckedOne_spec (hreach g hg)
    exact ⟨jg, by simp [jvRP, hreach g hg, htg]⟩
  · intro op hop
    exact javaLink_of_linked (hprims op hop)

end Correctness.EndToEnd.Java

/-- info: 'Correctness.EndToEnd.Java.java_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Java.java_end_to_end
