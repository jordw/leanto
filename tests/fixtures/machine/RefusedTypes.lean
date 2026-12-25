import Leanto
/-! Types that are refused by name for how they are made of themselves (tests/genout/refusals.sh). What is supported is in
tests/fixtures/small/Fixtures/NestedTypes.lean and NestedShapes.lean. -/
namespace Fixtures.RefusedTypes

/-- Inside of another type that is made of itself. -/
inductive Rose (α : Type) where | node (value : α) (kids : List (Rose α))
inductive Odd where | leaf | odd (r : Rose Odd)
@[leanto] def isLeaf (o : Odd) : Bool := match o with | .leaf => true | .odd _ => false
@[leanto] def count (os : List Odd) : Nat := os.length

/-- Lean's own `==` for a type inside of a list of itself has no equation. -/
inductive Tree where | node (kids : List Tree)
  deriving BEq
@[leanto] def same (a b : Tree) : Bool := a == b

/-- A field of its own type is none of those: translated. -/
inductive Chain where | one | more (c : Chain)
def Chain.isOne : Chain → Bool | .one => true | .more _ => false
@[leanto] def inside (n : Nat) : Bool := (if n == 0 then Chain.one else .more .one).isOne

/-- One type in itself at other arguments is no recursion. -/
@[leanto] def nested (x : Option (Option Nat)) : Nat := match x with | some (some n) => n | _ => 0

end Fixtures.RefusedTypes
