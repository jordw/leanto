import Leanto

/-! A function called as another model's type is in Go (`value`), and types that a model has from this one by way of another alone. -/
namespace P4A

@[leanto] inductive Page where | left | closed
@[leanto] structure Item where
  right : Page × UInt64
  type_ : List Page
@[leanto] structure Entry (α : Type) where
  kind : Except Nat Char
  of : α
@[leanto] def value (n : Nat) : Nat := n + 1
@[leanto] def page (n : Nat) : Page := if n % 2 == 0 then .left else .closed
@[leanto] def item (n : Nat) : Item := { right := (page n, 3), type_ := (List.range (n % 3)).map page }
@[leanto] def sizeOfPage (p : Page) : Nat := match p with | .left => 1 | .closed => 2
@[leanto] def sizeOfItem (i : Item) : Nat := sizeOfPage i.right.1 + i.right.2.toNat + i.type_.length
@[leanto] def entry (n : Nat) : Entry Nat := { kind := if n % 2 == 0 then .error n else .ok 'x', of := n }
@[leanto] def sizeOfEntry (e : Entry Nat) : Nat := (match e.kind with | .error n => n | .ok c => c.toNat) + e.of
@[leanto] def report (n : Nat) : String := s!"{value n} {sizeOfItem (item n)} {sizeOfEntry (entry n)}"

end P4A
