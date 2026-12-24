import Leanto
/-! A model whose recursive types and functions another one uses (Models/Uses). -/
namespace Rules
/-- With a list: the host has another form of it. -/
inductive Rule where
  | any (names : List String)
  | not (r : Rule)
inductive Plain where
  | leaf (n : Nat)
  | node (a b : Plain)
@[leanto] def allows (w : String) : Rule → Bool
  | .any ns => ns.contains w
  | .not r => !allows w r
@[leanto] def negate (r : Rule) : Rule := .not r
@[leanto] def sum : Plain → Nat
  | .leaf n => n
  | .node a b => sum a + sum b
@[leanto] def next (n : Nat) : Nat := n + 1
/-- `next` without checks is `nextCore` in some languages, unless there is one. -/
@[leanto] def nextCore (n : Nat) : Nat := n + 100
end Rules
