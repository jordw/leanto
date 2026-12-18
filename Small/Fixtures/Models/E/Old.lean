import Leanto
/-! Model E, old variant: `schema diff` sees removed/changed things in New. -/
namespace Small.Fixtures.Models.E

structure Thing where
  amount : Nat
  label : String
  deriving Repr

@[leanto] def op (t : Thing) (n : Nat) : Nat := t.amount + n

@[leanto] def gone (n : Nat) : Nat := n + 1

end Small.Fixtures.Models.E
