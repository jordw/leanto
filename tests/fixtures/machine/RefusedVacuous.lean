import Leanto
/-! What gen says of a spec that is proved and says nothing, beside one that is only tested (tests/genout/vacuous.sh). -/
namespace Fixtures.RefusedVacuous

@[leanto] def twice (n : Nat) : Nat := n + n
@[leanto] def thrice (n : Nat) : Nat := n + n + n

/-- Says nothing: a term equals itself. -/
def Spec.twiceIsTwice : Prop := ∀ n, twice n = twice n
theorem twiceIsTwice : Spec.twiceIsTwice := fun _ => rfl

/-- Says something, and has no proof. -/
@[leanto_unproved] def Spec.thriceAtLeast : Prop := ∀ n, n ≤ thrice n

end Fixtures.RefusedVacuous
