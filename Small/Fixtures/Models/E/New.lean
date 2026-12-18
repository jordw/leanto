import Leanto
/-! Model E, new variant: `gone` removed, `op`'s parameter changed type,
`Thing.label` renamed to `title` (a removed field), `Thing.extra` added. -/
namespace Small.Fixtures.Models.E

structure Thing where
  amount : Nat
  title : String
  extra : Bool
  deriving Repr

@[leanto] def op (t : Thing) (n : String) : Nat := t.amount + n.length

end Small.Fixtures.Models.E
