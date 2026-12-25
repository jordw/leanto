import Leanto
/-! Types made of themselves, with a type parameter that is used at one type: what a host puts where the parameter is, their
constructors check (tests/fixtures/small/Fixtures/RecursiveElements-check.sh). -/
namespace Small.Fixtures.RecursiveElements

structure Point where
  x : Nat

inductive Ints (α : Type) | leaf | node (l : Ints α) (key : α) (r : Ints α)
inductive Flags (α : Type) | leaf | node (l : Flags α) (key : α) (r : Flags α)
inductive Points (α : Type) | leaf | node (l : Points α) (key : α) (r : Points α)
inductive Small (α : Type) | leaf | node (l : Small α) (key : α) (r : Small α)
inductive Bag (α : Type) | leaf (xs : Array α) | node (l r : Bag α)

@[leanto] def sumInts : Ints Int → Int
  | .leaf => 0
  | .node l k r => sumInts l + k + sumInts r
@[leanto] def anyFlag : Flags Bool → Bool
  | .leaf => false
  | .node l k r => anyFlag l || k || anyFlag r
@[leanto] def sumPoints : Points Point → Nat
  | .leaf => 0
  | .node l k r => sumPoints l + k.x + sumPoints r
@[leanto] def sumSmall : Small UInt8 → Nat
  | .leaf => 0
  | .node l k r => sumSmall l + k.toNat + sumSmall r
@[leanto] def sumBag : Bag Nat → Nat
  | .leaf xs => xs.foldl (· + ·) 0
  | .node l r => sumBag l + sumBag r

end Small.Fixtures.RecursiveElements
