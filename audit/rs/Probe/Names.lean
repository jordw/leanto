import Leanto
/-! Names that collide with Rust keywords, prelude items and each other. -/
namespace Probe.Names

@[leanto] structure Result where
  ok : Bool
  value : Nat
  deriving Repr, BEq

@[leanto] structure Vec where
  x : Nat
  y : Nat

@[leanto] inductive Ordering where
  | lt | eq | gt
  deriving BEq, Repr

@[leanto] structure Codec where
  self : Nat
  type : String
  move : Bool

@[leanto] inductive Shape where
  | Some (n : Nat)
  | None
  | Box (w h : Nat)

@[leanto] def area : Shape → Nat
  | .Some n => n
  | .None => 0
  | .Box w h => w * h

@[leanto] def mkResult (match_ : Nat) (fn : Nat) (loop : Nat) : Result :=
  { ok := match_ > fn, value := match_ + fn + loop }

@[leanto] def type (x : Nat) : Nat := x + 1
@[leanto] def type_ (x : Nat) : Nat := x + 2
@[leanto] def useBoth (x : Nat) : Nat := type x + type_ x

@[leanto] def cmp3 (a b : Nat) : Ordering :=
  if a < b then .lt else if a == b then .eq else .gt

@[leanto] def codec (c : Codec) : String := c.type ++ toString c.self

@[leanto] def vecLen (v : Vec) : Nat := v.x + v.y

@[leanto] def report : List String :=
  [toString (area (.Some 3)), toString (area .None), toString (area (.Box 2 5)),
   toString (mkResult 3 2 1).value, toString (useBoth 10),
   toString (cmp3 1 2 == .lt), codec { self := 1, type := "a", move := true },
   toString (vecLen ⟨1, 2⟩)]

end Probe.Names
