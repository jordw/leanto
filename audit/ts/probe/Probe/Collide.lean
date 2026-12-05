import Probe.Common
/-! Declarations whose TS names collide: two Lean types sanitized to one
name, a type parameter named like a type of the module, two type parameters
that differ only in case. Kept apart from Probe.Misc because the generated
module does not load. -/
namespace Probe.Collide
open Probe

@[leanto] structure P₁ where a : Nat deriving Leanto.EncodeJson
@[leanto] structure P₂ where b : String deriving Leanto.EncodeJson
@[leanto] def mkP (n : Nat) : P₁ × P₂ := (⟨n⟩, ⟨toString n⟩)
-- type parameters
@[leanto] structure T where v : Nat deriving Leanto.EncodeJson
@[leanto] structure Box (t : Type) where
  val : t
  other : T
@[leanto] def boxIt (n : Nat) : Box Nat := ⟨n, ⟨n + 1⟩⟩
@[leanto] def unbox (b : Box Nat) : Nat := b.val + b.other.v
@[leanto] def twoParams {a A : Type} (x : a) (_y : A) : a := x
@[leanto] def useTwo (n : Nat) : Nat := twoParams n "s"

def cases : List String :=
  [case "mkP" [j 4] (mkP 4), case "unbox" [j 4] (unbox (boxIt 4)), case "useTwo" [j 4] (useTwo 4)]

#eval emit "Collide" cases
end Probe.Collide
