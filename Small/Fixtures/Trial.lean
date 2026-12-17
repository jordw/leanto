import Leanto
/-! Feedback from a first user's trial: string case conversion (ASCII,
as Lean defines it) and the full set of string comparisons. -/
namespace Small.Fixtures.Trial
open Leanto (EncodeJson DecodeJson)

@[leanto] def up (s : String) : String := s.toUpper

@[leanto] def down (s : String) : String := s.toLower

@[leanto] def strLe (a b : String) : Bool := a ≤ b

@[leanto] def strGe (a b : String) : Bool := a ≥ b

@[leanto] def strGt (a b : String) : Bool := a > b

@[leanto] def strLt (a b : String) : Bool := a < b

end Small.Fixtures.Trial
