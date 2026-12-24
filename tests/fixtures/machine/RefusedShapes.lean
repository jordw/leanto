import Leanto
/-! Types with fields of their own type that are refused for what else they have (tests/genout/refusals.sh). -/
namespace Fixtures.RefusedShapes
inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons {n : Nat} (x : Nat) (rest : Vec n) : Vec (n + 1)
@[leanto] def size {n : Nat} (_ : Vec n) : Nat := n
inductive Tips (α : Type) where
  | tip (xs : List α)
  | fork (l r : Tips α)
@[leanto] def isTip (t : Tips Nat) : Bool := match t with | .tip _ => true | .fork _ _ => false
end Fixtures.RefusedShapes
