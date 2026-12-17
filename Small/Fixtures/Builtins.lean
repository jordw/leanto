import Leanto
/-! User types named like target languages' built-ins (`Date`, `Time`):
generated code renames them (`Date_`) instead of shadowing the
language's own type in that file, in every language. -/
namespace Small.Fixtures.Builtins
open Leanto (EncodeJson DecodeJson)

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

@[leanto] def isLeap (d : Date) : Bool :=
  d.month == 2 && d.day == 29

structure Time where
  hour : Nat
  minute : Nat
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

@[leanto] def toMinutes (t : Time) : Nat :=
  t.hour * 60 + t.minute

end Small.Fixtures.Builtins
