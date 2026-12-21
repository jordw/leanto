import Leanto
/-! Model Owner's types, in a file of their own with no `@[leanto]` function:
they reach other models through Owner's generated file (Owner/Api's gen). -/
namespace Small.Fixtures.Models.Owner

/-- A session and its generation. -/
structure Session where
  generation : Nat
  deriving Repr, BEq

/-- A type no exported function of Owner mentions: Owner's file does not carry it. -/
structure Stray where
  n : Nat
  deriving Repr, BEq

end Small.Fixtures.Models.Owner
