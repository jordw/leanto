import tests.fixtures.small.Fixtures.Models.Rules.Api
/-! Uses another model's recursive types: directly, from a recursive function, and from a function that isn't exported. -/
namespace Uses
open Rules
@[leanto] def asks (r : Rule) : Bool := allows "x" (negate r)
@[leanto] def more (p : Plain) : Nat := sum p + 1
/-- A type of this model with the other's inside. -/
inductive Policy where
  | one (r : Rule) (p : Plain)
  | either (a b : Policy)
@[leanto] def holds (w : String) : Policy → Bool
  | .one r p => allows w r && 3 < sum p
  | .either a b => holds w a || holds w b
@[leanto] def times (n : Nat) : Nat → Nat
  | 0 => next n
  | k + 1 => times n k + nextCore k
def helper (n : Nat) : Nat := next (next n)
@[leanto] def twice (n : Nat) : Nat := helper n + helper (n + 1)
end Uses
