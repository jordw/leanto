import Leanto
/-! Types that are made of themselves inside of others, each in another way: refused by name (tests/genout/refusals.sh). -/
namespace Fixtures.RefusedTypes

/-- Through a list. -/
inductive Category where | leaf (n : Nat) | node (subs : List Category)
@[leanto] def isLeaf (c : Category) : Bool := match c with | .leaf _ => true | .node _ => false
/-- In a list of the caller's. -/
@[leanto] def count (cs : List Category) : Nat := cs.length

mutual
inductive Rule where | always | unless (e : Except_)
inductive Except_ where | never | when (r : Rule)
end
@[leanto] def isAlways (r : Rule) : Bool := match r with | .always => true | .unless _ => false

/-- Through a structure and an option. -/
inductive Step where | stop | go (next : Option (Nat × Step))
@[leanto] def stops (s : Step) : Bool := match s with | .stop => true | .go _ => false

/-- A field of its own type is none of those: translated. -/
inductive Chain where | one | more (c : Chain)
def Chain.isOne : Chain → Bool | .one => true | .more _ => false
@[leanto] def inside (n : Nat) : Bool := (if n == 0 then Chain.one else .more .one).isOne

/-- One type in itself at other arguments is no recursion. -/
@[leanto] def nested (x : Option (Option Nat)) : Nat := match x with | some (some n) => n | _ => 0

end Fixtures.RefusedTypes
