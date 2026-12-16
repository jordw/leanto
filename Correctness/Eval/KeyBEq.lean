import Leanto.IR.Value

/-!
# A key's `BEq` is equality

`Key.beq` (Leanto/IR/Value.lean) is `true` exactly on equal keys, so `Key` is a
`LawfulBEq` (and, its `Hashable` being a function, a `LawfulHashable`): what the
`Std.HashMap` lemmas ask of the evaluator's map keys.
-/

namespace Correctness.Eval

open Leanto.IR.Eval

mutual
theorem key_beq_iff : ∀ a b : Key, Key.beq a b = true ↔ a = b
  | .nat a, b | .int a, b | .uint _ a, b | .sint _ a, b | .bool a, b | .str a, b | .char a, b => by
    cases b <;> simp [Key.beq]
  | .prod a c, b => by
    cases b <;> simp [Key.beq, key_beq_iff a, key_beq_iff c]
  | .obj _ _ _ fs, b => by
    cases b <;> simp [Key.beq, key_beqFields_iff fs, and_assoc]

theorem key_beqFields_iff : ∀ fs gs : List (String × Key), Key.beqFields fs gs = true ↔ fs = gs
  | [], gs => by cases gs <;> simp [Key.beqFields]
  | (f, k) :: fs, gs => by
    cases gs with
    | nil => simp [Key.beqFields]
    | cons g gs => obtain ⟨g, l⟩ := g; simp [Key.beqFields, key_beq_iff k, key_beqFields_iff fs]
end

instance : LawfulBEq Key where
  eq_of_beq h := (key_beq_iff _ _).mp h
  rfl := (key_beq_iff _ _).mpr rfl

example : LawfulHashable Key := inferInstance

end Correctness.Eval

/-- info: 'Correctness.Eval.key_beq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.Eval.key_beq_iff
