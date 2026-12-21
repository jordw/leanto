import Leanto
/-! Codec-name clashes (Leanto/Small/Gen.lean `json`, Leanto/Schema/Schema.lean
`codecFields`): ordinary types whose names spell what a generic instantiation's
codec name spells without a separator -- `TrailNat` against `Trail Nat`,
`TrailListNat` against `Trail (List Nat)` -- plus `TrailOfNat`, the ordinary
name the separated spelling of `Trail Nat` would take. Every type is in an
exported signature, so each is a candidate for a generated JSON codec. -/
namespace Small.Fixtures.CodecClash
open Leanto (EncodeJson DecodeJson)

structure TrailNat where
  total : Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def trailNatTotal (t : TrailNat) : Nat := t.total

@[leanto] def mkTrailNat (n : Nat) : TrailNat := { total := n }

structure TrailListNat where
  rows : List (List Nat)
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def trailListNatRows (t : TrailListNat) : Nat :=
  t.rows.foldl (fun a r => a + r.length) 0

@[leanto] def mkTrailListNat (xs : List Nat) : TrailListNat := { rows := [xs, xs.reverse] }

structure TrailOfNat where
  total : Nat
  note : String
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def trailOfNatTotal (t : TrailOfNat) : Nat := t.total + t.note.length

@[leanto] def mkTrailOfNat (n : Nat) : TrailOfNat := { total := n, note := "of" }

structure Trail (α : Type) where
  label : String
  seen : List α
  best : Option Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def startTrail (label : String) (xs : List Nat) : Trail Nat :=
  { label := label, seen := xs, best := xs.head? }

@[leanto] def trailSum (t : Trail Nat) : Nat := t.seen.foldl (· + ·) 0

@[leanto] def rowsOf (xs : List Nat) : Trail (List Nat) :=
  { label := "rows", seen := [xs, xs.reverse], best := none }

@[leanto] def trailRows (t : Trail (List Nat)) : Nat :=
  t.seen.foldl (fun a r => a + r.length) t.label.length

end Small.Fixtures.CodecClash
