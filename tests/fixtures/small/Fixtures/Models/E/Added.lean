import Leanto
/-! Model E, added variant: only additions over Old (one operation). -/
namespace Small.Fixtures.Models.E

structure Thing where
  amount : Nat
  label : String
  deriving Repr

@[leanto] def op (t : Thing) (n : Nat) : Nat := t.amount + n

@[leanto] def gone (n : Nat) : Nat := n + 1

@[leanto] def extra (n : Nat) : Nat := n + n

end Small.Fixtures.Models.E
