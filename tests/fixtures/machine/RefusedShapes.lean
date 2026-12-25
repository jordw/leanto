import Leanto
/-! Types with fields of their own type that are refused for what else they have (tests/genout/refusals.sh). -/
namespace Fixtures.RefusedShapes
inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (x : Nat) (rest : Vec n) : Vec (n + 1)
@[leanto] def size {n : Nat} (_ : Vec n) : Nat := n
end Fixtures.RefusedShapes
