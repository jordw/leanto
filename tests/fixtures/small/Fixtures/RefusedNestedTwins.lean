import Leanto
/-! Types made of themselves that hold what holds them, in a list: their lists can't be converted for the host, and gen says why. -/
namespace Small.Fixtures.RefusedNestedTwins
open Leanto

structure Box where
  c : List (Map Nat Box)
  n : Nat

inductive Rose (α : Type) where
  | node (value : α) (kids : List (Rose α))

@[leanto] def boxed (b : Box) : Nat := b.n
@[leanto] def twice (r : Rose (Rose Nat)) : Nat :=
  match r with
  | .node (.node v _) _ => v

end Small.Fixtures.RefusedNestedTwins
