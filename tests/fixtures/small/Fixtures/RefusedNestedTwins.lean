import Leanto
/-! A type that holds itself in a `Map` in a list: its lists can't be converted for the host, and gen says why. -/
namespace Small.Fixtures.RefusedNestedTwins
open Leanto

structure Box where
  c : List (Map Nat Box)
  n : Nat

@[leanto] def boxed (b : Box) : Nat := b.n

end Small.Fixtures.RefusedNestedTwins
