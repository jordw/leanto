import Leanto
import Std.Data.HashMap
/-! Types for the host-boundary tests in audit/go/driver/host_test.go. -/
namespace Probe.Host
open Std

@[leanto] inductive Color where
  | red | green
  deriving Repr, BEq

@[leanto] inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

@[leanto] structure Order where
  color : Color
  shape : Shape
  items : List Nat
  note : Option String

@[leanto] def area : Shape → Nat
  | .circle r => 3 * r * r
  | .rect w h => w * h

@[leanto] def describe (o : Order) : String :=
  s!"{match o.color with | .red => "red" | .green => "green"} {area o.shape} {o.items.length}"

@[leanto] inductive Node where
  | mk (kids : List Node)

@[leanto] def depth : Node → Nat
  | .mk kids => 1 + (kids.attach.map fun ⟨k, _⟩ => depth k).foldl max 0

@[leanto] def strInfo (s : String) : String :=
  s!"{s.length} {s.utf8ByteSize} {(s.toList.map Char.utf8Size).sum} {s.toList.length}"

@[leanto] def charInfo (c : Char) : String := s!"{c.toNat} {(String.singleton c).utf8ByteSize} {c.utf8Size}"

@[leanto] structure Log where
  entries : List Nat
  n : Nat

@[leanto] def wrap (xs : List Nat) : Log := { entries := xs, n := xs.length }
@[leanto] def total (l : Log) : Nat := l.entries.foldl (· + ·) 0

@[leanto] def bump (m : HashMap Nat Nat) (k : Nat) : HashMap Nat Nat := m.insert k (m.getD k 0 + 1)
@[leanto] def getK (m : HashMap Nat Nat) (k : Nat) : Nat := m.getD k 0

@[leanto] def flat (ls : List (List Nat)) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  for l in ls do
    acc := acc ++ l
  return acc

#eval strInfo "aé𝄞"
end Probe.Host
