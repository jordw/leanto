import Leanto
/-! Model Tagged's type, tagged `@[leanto]` itself, in a file of its own with
no function: still a type, never an operation, and it comes through Tagged's
generated file (Tagged/Public's gen). -/
namespace Small.Fixtures.Models.Tagged

/-- A session and its generation, exported with its model. -/
@[leanto] structure Session where
  generation : Nat
  deriving Repr, BEq

end Small.Fixtures.Models.Tagged
