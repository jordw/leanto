import Leanto

/-!
A constant export (no arguments) beside a function with a proved spec:
`--require-spec=all` exempts the constant (its value is in the schema) and
requires the spec for the function. Run by tests/genout/constant.sh.
-/

namespace Fixtures.ConstantExport

/-- The answer used throughout. -/
@[leanto] def answer : Nat := 42

/-- Twice the input. -/
@[leanto] def doubled (n : Nat) : Nat := n + n

namespace Spec

/-- `doubled` never shrinks its input. -/
def doubled_ge : Prop := ∀ n, n ≤ doubled n

end Spec

theorem doubled_ge : Spec.doubled_ge := by
  intro n
  simp only [doubled]
  omega

end Fixtures.ConstantExport
