import Leanto
/-! Generic host twins (Leanto/Frontend/HostTwin.lean): at the boundary lists are the host's arrays,
and the conversion is written in Lean and proved with the rest.

- `Trail` is a generic structure with a list field of its own (as `Leanto.Frontend.WorkflowRun`):
  it gets a twin with the same parameter.
- `Leanto.Step` has no list field of its own, only a list argument (as in the workflow apps): it
  is mapped through, its arguments' twins in place of its arguments.
Each is used by exported functions, as an argument and as a result. -/
namespace Small.Fixtures.HostTwins
open Leanto (EncodeJson DecodeJson)

structure Trail (α : Type) where
  label : String
  seen : List α
  best : Option Nat
  deriving Repr, BEq, EncodeJson, DecodeJson

@[leanto] def startTrail (label : String) (xs : List Nat) : Trail Nat :=
  { label := label, seen := xs, best := xs.head? }

@[leanto] def extend (t : Trail Nat) (n : Nat) : Trail Nat :=
  { t with seen := n :: t.seen, best := some n }

@[leanto] def trailSum (t : Trail Nat) : Nat := t.seen.foldl (· + ·) 0

/-- The argument of the twin is itself a list. -/
@[leanto] def trailRows (t : Trail (List Nat)) : Nat := t.seen.foldl (fun a r => a + r.length) t.label.length

@[leanto] def rowsOf (xs : List Nat) : Trail (List Nat) :=
  { label := "rows", seen := [xs, xs.reverse], best := none }

/-- A step with a list state and a list result: the lists are arrays at the boundary. -/
@[leanto] def begin (xs : List String) : Leanto.Step (List String) Nat (List Nat) :=
  if xs.isEmpty then .done [] else .await xs xs.length

@[leanto] def advance (s : Leanto.Step (List String) Nat (List Nat)) (n : Nat) : Leanto.Step (List String) Nat (List Nat) :=
  match s with
  | .await st r => .await (toString n :: st) (r + n)
  | .done xs => .done (n :: xs)

@[leanto] def finish (s : Leanto.Step (List String) Nat (List Nat)) : List Nat :=
  match s with
  | .done r => r
  | .await st r => r :: st.map String.length

end Small.Fixtures.HostTwins
