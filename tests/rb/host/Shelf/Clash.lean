import Leanto
-- Functions whose Ruby names would be one (findings #11 and #20 of
-- audit/rb/REPORT.md): `countBelow` is `count_below` and `CountBelow` keeps
-- its Lean name, so neither name depends on the other function; and
-- `gen/shelf.rb` loads the whole library
namespace Shelf.Clash

@[leanto] def countBelow (xs : List Int) (t : Int) : Nat := (xs.filter (· < t)).length
@[leanto] def CountBelow (xs : List Int) (t : Int) : Nat := countBelow xs t + 100
@[leanto] def count_below? (xs : List Int) : Bool := xs.isEmpty

def helper (n : Nat) : Nat := n * 2
@[leanto] def doubled (n : Nat) : Nat := helper n

end Shelf.Clash
