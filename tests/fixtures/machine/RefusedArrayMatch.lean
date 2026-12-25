import Leanto
/-! A `match` on the constructor of an array, refused with what to write (tests/genout/refusals.sh). -/
namespace Fixtures.RefusedArrayMatch
inductive Rule where
  | leaf (n : Nat)
  | any (ps : Array Nat)
@[leanto] def inside (r : Rule) : Nat := match r with
  | .leaf n => n
  | .any ⟨ps⟩ => ps.length
@[leanto] def alone (a : Array Nat) : Nat := match a with | ⟨xs⟩ => xs.length
end Fixtures.RefusedArrayMatch
