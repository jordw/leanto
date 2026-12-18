import Leanto
/-! Model B: a decision's amount and its votes. -/
namespace Small.Fixtures.Models.B
open Leanto (EncodeJson DecodeJson)

/-- A decision: an amount, and the votes cast for it. -/
structure Decision where
  amount : Nat
  votes : List Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

/-- The amount plus every vote. -/
@[leanto] def total (d : Decision) : Nat :=
  d.amount + d.votes.foldl (fun acc v => acc + v) 0

/-- One more on the amount. -/
@[leanto] def bump (d : Decision) : Decision :=
  { d with amount := d.amount + 1 }

end Small.Fixtures.Models.B
