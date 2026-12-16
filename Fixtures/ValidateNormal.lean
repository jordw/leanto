import Leanto

/-! Translation validation of the forms the normal-form rungs prove
(Leanto/Validate.lean, `normalLemmas`, `inlinedLib`): a small library function
lowering inlines (`Char.isDigit`), fixed-width arithmetic printed as notation,
a list `match` with a catch-all arm against the transcription's nested
matches, a `Char` built from its code point (`Char.toUpper`), and `==` against
`decide (· = ·)`. `tests/validate/Mutant.lean` checks that each is proved, and
that a wrong transcription of each is not. Not in the `Fixtures` root: a
module of its own. -/

namespace Fixtures.ValidateNormal

/-- `Char.isDigit`, which lowering inlines: its body compares code points. -/
@[leanto] def allDigits (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

/-- Fixed-width arithmetic: the transcription writes the operators as the source does. -/
@[leanto] def mix (a b : UInt32) : UInt32 := (a + b) * 3 - (a &&& b)

/-- A `match` with a catch-all arm; the transcription matches one cell at a time. -/
@[leanto] def firstTwo (xs : List Nat) : Nat :=
  match xs with
  | a :: b :: _ => a + b
  | _ => 0

/-- `Char.toUpper`, a library function that builds a `Char` from its code point. -/
@[leanto] def upper (s : String) : List Char := s.toList.map Char.toUpper

/-- An `Int64` literal, a comparison and `==`. -/
@[leanto] def bounded (x : Int64) : Bool := x < 100 && x * 2 == 10

end Fixtures.ValidateNormal
