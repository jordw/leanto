import Leanto
/-! A map whose values hold lists, which the host has in another form, and beside it a map of numbers, which stays the map that it is: also in a
function that takes both, and what one function gives another takes. -/
namespace Small.Fixtures.MapBeside

@[leanto] structure Tagged where
  tags : List Nat
@[leanto] structure Book where
  pages : Leanto.Map String Tagged

@[leanto] def pagesIn (b : Book) : Nat := b.pages.toList.length
@[leanto] def book (names : List String) : Book := ⟨names.foldl (fun m n => m.insert n ⟨[n.length]⟩) {}⟩
@[leanto] def noCounts : Leanto.Map String Nat := {}
/-- Takes a map of numbers beside a type that holds a list. -/
@[leanto] def count (m : Leanto.Map String Nat) (name : String) (p : Tagged) : Leanto.Map String Nat := m.insert name (m.getD name 0 + p.tags.length)
@[leanto] def entries (m : Leanto.Map String Nat) : List String := m.toList.map fun (k, v) => s!"{k}={v}"

end Small.Fixtures.MapBeside
