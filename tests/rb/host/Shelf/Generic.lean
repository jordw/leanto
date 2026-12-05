import Leanto
-- A type parameter printed as `A` next to a type named `A` (RBS type
-- variables are capitalised; named types are written absolutely)
namespace Shelf.Generic

@[leanto] structure A where
  n : Nat
  deriving Leanto.EncodeJson

@[leanto] structure Box (α : Type) where
  v : α
  a : A
  deriving Leanto.EncodeJson

@[leanto] inductive Tree (a : Type) where
  | leaf (x : a)
  | node (l r : Tree a)

@[leanto] def unbox (b : Box Nat) : Nat := b.v + b.a.n
@[leanto] def rebox (b : Box A) : Box A := { b with v := b.a }
@[leanto] def size : Tree A → Nat
  | .leaf _ => 1
  | .node l r => size l + size r

end Shelf.Generic
