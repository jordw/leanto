import Leanto
/-! What is in a map, a set and an option in an option that a host made (tests/genout/held-maps.sh). -/
namespace Held
structure Box where
  counts : Leanto.Map String Nat
  deriving BEq
/-- one in an option in an option -/
@[leanto] def deep (o : Option (Option Nat)) : Nat := match o with | some (some n) => n | some none => 1 | none => 0
@[leanto] def find (m : Leanto.Map String Nat) (k : String) : Nat := (m.get? k).getD 0
@[leanto] def has (s : Leanto.Set String) (k : String) : Bool := s.contains k
@[leanto] def put (b : Box) (k : String) (n : Nat) : Box := { b with counts := b.counts.insert k n }
@[leanto] def total (b : Box) : Nat := b.counts.toList.foldl (fun a (_, n) => a + n) 0
@[leanto] def nest (m : Leanto.Map Nat (Leanto.Map String Nat)) : Nat := m.toList.length
/-- Every Java value of its class is one of these: of a map of options of it the keys are checked all the same. -/
inductive Pick where
  | nothing
  | one (n : Nat)
@[leanto] def picks (m : Leanto.Map String (Option Pick)) : Nat := m.size
end Held
