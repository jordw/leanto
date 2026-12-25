import tests.fixtures.small.Fixtures.Models.FreeParts.Api
/-! A type made of itself with a constructor that has the name of another model's type (tests/genout/free-across.sh). -/
namespace Small.Fixtures.Models.FreeChain
inductive Node where
  | empty
  | item (x : FreeParts.Item) (rest : Node)
  | two (l r : Node)
/-- The same in one that isn't. -/
inductive Slot where
  | none
  | item (x : FreeParts.Item) (n : Nat)
@[leanto] def slot (s : Slot) : Nat := match s with
  | .none => 0
  | .item x n => FreeParts.weight x + n
@[leanto] def sum (n : Node) : Nat := match n with
  | .empty => 0
  | .item x rest => FreeParts.weight x + sum rest
  | .two l r => sum l + sum r
@[leanto] def chain (n : Nat) (on : Node) : Node := (List.range n).foldl (fun r i => .item ⟨i⟩ r) on
end Small.Fixtures.Models.FreeChain
