/-!
# Hint lemmas for translation validation (proofs-0.8 M2)

Lemmas the tactics of `Leanto/Validate.lean` may use as simp lemmas when this
module is in the environment `gen --validate` elaborates in (it imports this
module when it finds it; a host project does not have it, and gets the tactics
without these lemmas, so the functions that need them are tested only).

Each is proved here, with no assumption beyond Lean's own definitions.

* `int_neg_eq`, `int_sub_eq`, `negSucc_eq`: the printer writes `Int.neg` and
  `Int.sub` as the functions Lower/Prims.lean maps the primitives to, and a
  `Int.negSucc` pattern is a negation; these rewrite them to the operators
  `omega` reads (`Fixtures.Regress.payload`).
* `foldl_acc_add`: a `List.foldl` with `+` and an accumulator is the sum of the
  list plus the accumulator (the shape of a list loop with a `Nat` accumulator).
* `forIn_array_foldl`: a `for` loop over an `Array` that only yields an
  accumulator is `Array.foldl`. This is the shape of `Fixtures.ArrayLoops.sumArr`,
  whose plain IR is an index loop. The printer does not transcribe arrays or
  loops yet (proposals/proofs-0.8.md, M2), so no function uses this lemma today.
-/

namespace Correctness.Validate.Hints

theorem int_neg_eq (a : Int) : Int.neg a = -a := rfl

theorem int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl

theorem negSucc_eq (n : Nat) : Int.negSucc n = -((n : Int) + 1) := by omega

theorem foldl_acc_add : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    show List.foldl (· + ·) (acc + x) xs = acc + List.foldl (· + ·) (0 + x) xs
    rw [ih (acc + x), ih (0 + x)]
    omega

theorem forIn_array_foldl {α β : Type} (f : β → α → β) (xs : Array α) (init : β) :
    Id.run (forIn xs init (fun x r => pure (ForInStep.yield (f r x)))) = xs.foldl f init := by
  simp

end Correctness.Validate.Hints

/-- info: 'Correctness.Validate.Hints.int_neg_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.int_neg_eq

/-- info: 'Correctness.Validate.Hints.foldl_acc_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.foldl_acc_add

/-- info: 'Correctness.Validate.Hints.forIn_array_foldl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.forIn_array_foldl

/-- info: 'Correctness.Validate.Hints.int_sub_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.int_sub_eq

/-- info: 'Correctness.Validate.Hints.negSucc_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Validate.Hints.negSucc_eq
