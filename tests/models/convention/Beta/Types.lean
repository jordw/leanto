import Leanto
/-! Beta's types, in a file of their own with no `@[leanto]` function: they
reach other models through Beta's generated file (Beta.Api's gen). -/
namespace App.Beta

/-- A ballot: who it is for, and the votes cast. -/
structure Ballot where
  choice : String
  votes : List Nat
  deriving Repr, BEq

end App.Beta
