import Correctness.Validate.DeepIr
import Fixtures.Deep

/-!
# Translation validation for Fixtures.Deep (proposals/proofs-0.8.md, M0)

`f = f_ir` for each function the printer transcribes (DeepIr.lean): the
source `f` and its typed transcription agree on every input. Proved by
`funext` and `fun_induction` on the source (the spike's automation,
`docs/spikes/proofs-0.8/Stage1Translation.lean`, sections 1–3).
-/

namespace Correctness.Validate.Deep

open Fixtures.Deep

theorem sumList_eq : Fixtures.Deep.sumList = Fixtures.Deep.sumList_ir := by
  funext xs
  fun_induction Fixtures.Deep.sumList xs with
  | case1 => rfl
  | case2 x xs ih => simp only [Fixtures.Deep.sumList_ir, ih]

theorem triangle_eq : Fixtures.Deep.triangle = Fixtures.Deep.triangle_ir := by
  funext n
  fun_induction Fixtures.Deep.triangle n with
  | case1 => rw [Fixtures.Deep.triangle_ir]; simp
  | case2 n ih => rw [Fixtures.Deep.triangle_ir]; simp [ih]

theorem evens_eq : Fixtures.Deep.evens = Fixtures.Deep.evens_ir := by
  funext xs
  fun_induction Fixtures.Deep.evens xs with
  | case1 => rfl
  | case2 x xs h ih => simp_all [Fixtures.Deep.evens_ir, beq_iff_eq]
  | case3 x xs h ih => simp_all [Fixtures.Deep.evens_ir, beq_iff_eq]

end Correctness.Validate.Deep

/-- info: 'Correctness.Validate.Deep.sumList_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Deep.sumList_eq

/-- info: 'Correctness.Validate.Deep.triangle_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Deep.triangle_eq

/-- info: 'Correctness.Validate.Deep.evens_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Deep.evens_eq
