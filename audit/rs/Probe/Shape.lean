import Leanto
/-! The same generic structure at two type arguments, one an `Option`. -/
namespace Probe.Shape
@[leanto] structure Box' (α : Type) where
  v : Option α
  all : List α
@[leanto] def boxNat (xs : List Nat) : Box' Nat := { v := xs.head?, all := xs }
@[leanto] def boxOpt (xs : List (Option Nat)) : Box' (Option Nat) := { v := xs.head?, all := xs }
@[leanto] def report : List String := [toString (boxNat [1]).all.length, toString (boxOpt [none]).all.length]
end Probe.Shape
