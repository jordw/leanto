import Leanto
/-! What the contract says is checked of the arguments, in each language (tests/genout/argument-checks.sh). -/
namespace Fixtures.ArgumentChecks

inductive Reason where | broken | late
structure Window where
  opens : Nat
  closes : Nat
  ok : opens ≤ closes

@[leanto] def pay (r : Reason) (w : Window) : Nat := match r with | .broken => w.closes | .late => 0
/-- In Ruby this is two methods, and one doesn't check. -/
@[leanto] def most (xs : List Nat) : Nat := xs.foldl max 0
theorem pay_late (w) : pay .late w = 0 := rfl

end Fixtures.ArgumentChecks
