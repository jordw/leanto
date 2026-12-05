import Probe.Common
import Std.Data.HashMap
/-! Functions the host boundary tests (audit/ts/boundary.test.ts) call with
values built by host code rather than decoded by a codec. -/
namespace Probe.Host
open Probe Std

@[leanto] structure Pt where
  x : Int
  y : Int
  deriving BEq, Hashable, Leanto.EncodeJson

@[leanto] inductive Shape where
  | circle (r : Nat)
  | square (s : Nat)
  deriving Leanto.EncodeJson

@[leanto] def lookup (m : HashMap Pt Nat) (k : Pt) : Option Nat := m.get? k
@[leanto] def lookupPair (m : HashMap (Nat × Nat) String) (k : Nat × Nat) : Option String := m[k]?
@[leanto] def bump (m : HashMap Pt Nat) (k : Pt) : HashMap Pt Nat := m.insert k (m.getD k 0 + 1)
@[leanto] def ptEq (a b : Pt) : Bool := a == b
@[leanto] def area (s : Shape) : Nat := match s with | .circle r => 3 * r * r | .square s => s * s
@[leanto] def total (xs : List Nat) : Nat := xs.foldl (· + ·) 0
@[leanto] def dec (a : Nat) : Nat := a - 1
@[leanto] def isZero (a : Nat) : Bool := a == 0
@[leanto] def len (s : String) : Nat := s.length
@[leanto] def chars (s : String) : List Char := s.toList
@[leanto] def keep (xs : List Nat) : List Nat × Nat := (xs, xs.length)
@[leanto] def u8inc (a : UInt8) : UInt8 := a + 1
@[leanto] def u8le (a b : UInt8) : Bool := a ≤ b

def cases : List String :=
  [case "lookup" [] (lookup (HashMap.ofList [(⟨1, 2⟩, 5)]) ⟨1, 2⟩),
   case "lookupPair" [] (lookupPair (HashMap.ofList [((1, 2), "a")]) (1, 2)),
   case "bump" [] ((bump (bump {} ⟨0, 0⟩) ⟨0, 0⟩).get? ⟨0, 0⟩)]

#eval emit "Host" cases
end Probe.Host
