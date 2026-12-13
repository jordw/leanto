import Leanto

/-! Translation validation of more forms (proofs-0.8 M2): character, signed
fixed-width and `Float` literals, `Except`, `Option.some`/`none`, and the list
functions `List.sum` and `List.contains` that lowering maps to primitives, and
`Array.size` and `Array.foldl`.
`tests/validate/run.sh` checks each label in all six languages, and
`tests/validate/Mutant.lean` checks that a wrong transcription of each is not
proved. Not in the `Fixtures` root: a module of its own. -/

namespace Fixtures.ValidateMore

/-- A character literal: its code point is the transcription's. -/
@[leanto] def bang : Char := '!'

/-- A signed fixed-width literal, wrapped as `Int8` wraps it. -/
@[leanto] def minusOne : Int8 := -1

/-- A `Float` literal: its bits, through `Float.ofBits`. -/
@[leanto] def half : Float := 0.5

/-- `Except`: a value, or an error message. -/
@[leanto] def safeDiv (a b : Nat) : Except String Nat :=
  if b = 0 then .error "division by zero" else .ok (a / b)

/-- `Option.some` and `Option.none`. -/
@[leanto] def positive (n : Nat) : Option Nat :=
  if n > 0 then some n else none

/-- `List.sum`: a primitive. -/
@[leanto] def total (xs : List Nat) : Nat := xs.sum

/-- `List.contains`: a primitive. -/
@[leanto] def hasOne (xs : List Nat) : Bool := xs.contains 1

/-- `Array.size` and `Array.foldl`: lowering gives them the list primitives'
names, so the container of the argument picks the Lean function. -/
@[leanto] def arrSize (xs : Array Nat) : Nat := xs.size

@[leanto] def arrSum (xs : Array Nat) : Nat := xs.foldl (fun acc x => acc + x) 0

end Fixtures.ValidateMore
