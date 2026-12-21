import Leanto
/-! Exported functions over nested lists: the boundary shapes are the
host's (arrays), the core's rt.List stays internal. -/
namespace Small.Fixtures.Lists
open Leanto (EncodeJson DecodeJson)

structure Bag where
  items : List Nat
  label : String
  deriving Repr, BEq, DecidableEq, EncodeJson, DecodeJson

@[leanto] def totalBag (b : Bag) : Nat := b.items.foldl (· + ·) 0

@[leanto] def bagOf (xs : List Nat) (s : String) : Bag := { items := xs, label := s }

@[leanto] def sumOpt (xs : Option (List Nat)) : Nat :=
  match xs with
  | none => 0
  | some ys => ys.foldl (· + ·) 0

@[leanto] def shifted (xs : List (Nat × List Nat)) : List Nat :=
  xs.flatMap (fun p => p.2.map (· + p.1))

end Small.Fixtures.Lists
