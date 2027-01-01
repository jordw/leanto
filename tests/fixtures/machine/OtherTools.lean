import Leanto
/-! What gofmt and clippy have to say of: a comment with specs, lists and indented lines; numbers of 64 bits that are compared. -/
namespace Fixtures.OtherTools

/-- The smaller of two.

- a list
- of two

An example:

    least 3 4
      = 3

It ends here. -/
@[leanto] def least (a b : UInt64) : UInt64 := if a < b then a else b
@[leanto] def within (a b c : UInt64) : Bool := a ≤ b && !(c < b) && a != c
structure Ranked (α : Type) where
  rank : α
  name : String
@[leanto] def higher (r s : Ranked UInt64) : Bool := decide (s.rank ≤ r.rank)
@[leanto] def sorted (xs : List UInt64) : List UInt64 := xs.mergeSort fun a b => decide (a ≤ b)
/-- Code at the end:
    twice 2 -/
@[leanto] def twice (n : Nat) : Nat := n + n

def Spec.ge : Prop := ∀ n, n ≤ twice n
theorem ge : Spec.ge := fun n => by unfold twice; omega
end Fixtures.OtherTools
