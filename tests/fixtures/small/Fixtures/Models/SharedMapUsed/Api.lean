import tests.fixtures.small.Fixtures.Models.SharedMap.Api
/-! Takes SharedMap's `Book`, and gives it one: with the map that SharedMap's file has, not one of its own. -/
namespace Small.Fixtures.Models.SharedMapUsed
open SharedMap

@[leanto] def pagesIn (b : Book) : Nat := b.pages.toList.length
@[leanto] def graded (e : E) (n : Nat) : Except String Nat := if n == 0 then .error "none" else .ok (code e + n)
@[leanto] def report (n : Nat) : String := s!"{pagesIn (book n)} {String.intercalate "," ((book n).pages.toList.map fun (k, t) => s!"{k}:{t.tags.length}")} {match graded .worse n with | .error e => e | .ok n => toString n}"

end Small.Fixtures.Models.SharedMapUsed
