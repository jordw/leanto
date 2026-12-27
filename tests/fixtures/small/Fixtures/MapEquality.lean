import Leanto
/-! `==` of maps, sets and types that hold them, which derive it: by the entries, whatever order they came in. -/
namespace Small.Fixtures.MapEquality
open Leanto

structure Stock where
  items : Leanto.Map String Nat
  seen : Leanto.Set Nat
  deriving BEq, Repr, Hashable

def up (n : Nat) : Leanto.Map Nat Nat := (List.range n).foldl (fun m k => m.insert k (k * k)) {}
def down (n : Nat) : Leanto.Map Nat Nat := (List.range n).foldl (fun m k => m.insert (n - 1 - k) ((n - 1 - k) * (n - 1 - k))) {}

@[leanto] def sameMap (a b : Leanto.Map Nat Nat) : Bool := a == b
@[leanto] def sameStock (a b : Stock) : Bool := a == b

@[leanto] def report (n : Nat) : String :=
  let a : Stock := ⟨Leanto.Map.ofList [("a", n), ("b", 1), ("c", 2)], Leanto.Set.ofList [1, 2, n]⟩
  let b : Stock := ⟨Leanto.Map.ofList [("c", 2), ("b", 1), ("a", n)], Leanto.Set.ofList [n, 2, 1]⟩
  let c : Stock := { b with items := b.items.insert "b" n }
  let say (b : Bool) : String := if b then "y" else "n"
  say (sameMap (up (n % 20)) (down (n % 20))) ++ say (sameMap (up (n % 20)) ((down (n % 20)).insert 3 9)) ++
    say (sameStock a b) ++ say (sameStock a c) ++ say (a.seen == c.seen) ++ say (a != b)

end Small.Fixtures.MapEquality
