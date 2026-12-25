import tests.fixtures.small.Fixtures.Models.CtorParts.Api
/-! Constructors with the names of another model's types, which are in their fields too (tests/genout/ctor-names.sh). `Bag` has a list,
so that it is there in two forms. -/
namespace Small.Fixtures.Models.CtorUses
inductive Tree where
  | item (x : CtorParts.Item)
  | bag (b : CtorParts.Bag) (kids : List Tree)
/-- Its constructors are the other model's types, and hold the other one of them. -/
inductive Cross where
  | item (b : CtorParts.Bag)
  | bag (x : CtorParts.Item)
mutual
@[leanto] def total (t : Tree) : Nat := match t with
  | .item x => CtorParts.weight x
  | .bag b kids => CtorParts.inBag b + totals kids
def totals (ts : List Tree) : Nat := match ts with
  | [] => 0
  | t :: rest => total t + totals rest
end
@[leanto] def make (n : Nat) : Tree := .bag ⟨List.range n⟩ ((List.range n).map fun i => .item ⟨i⟩)
@[leanto] def crossed (c : Cross) : Nat := match c with
  | .item b => CtorParts.inBag b
  | .bag x => CtorParts.weight x
@[leanto] def swap (n : Nat) : Cross := if n % 2 = 0 then .item ⟨[n, n]⟩ else .bag ⟨n⟩
/-- A name of the other model's in a text is text. -/
@[leanto] def named (x : CtorParts.Item) : String := "Item and Api.Item " ++ toString x.id
end Small.Fixtures.Models.CtorUses
