import Leanto
/-! Functions whose arguments are of each kind of type; what a caller can pass that isn't of it is refused (tests/genout/refuses.sh). -/
namespace Fixtures.Refuses
open Leanto

inductive Reason where | broken | late
structure Line where
  sku : String
  qty : Nat
  note : Option String
inductive Action where
  | nothing
  | refund (cents : Nat) (reason : Reason)
  | send (to : String × UInt8) (lines : List Line)

@[leanto] def onNat (x : Nat) : Nat := x + 1
@[leanto] def onInt (x : Int) : Int := x + 1
@[leanto] def onBool (x : Bool) : Nat := if x then 1 else 0
@[leanto] def onStr (x : String) : Nat := x.length
@[leanto] def onChar (x : Char) : Nat := x.toNat
@[leanto] def onU8 (x : UInt8) : Nat := x.toNat
@[leanto] def onU64 (x : UInt64) : Nat := x.toNat
@[leanto] def onReason (x : Reason) : Nat := match x with | .broken => 1 | .late => 2
@[leanto] def onLine (x : Line) : Nat := x.qty
@[leanto] def onAction (x : Action) : Nat := match x with | .nothing => 0 | .refund c _ => c | .send _ ls => ls.length
@[leanto] def onOption (x : Option Nat) : Nat := x.getD 0
@[leanto] def onOptions (x : Option (Option Nat)) : Nat := match x with | none => 0 | some none => 1 | some (some n) => n
@[leanto] def onPair (x : Nat × Reason) : Nat := x.1 + onReason x.2
@[leanto] def onArray (x : Array Reason) : Nat := x.size
@[leanto] def onList (x : List (List Nat)) : Nat := x.length
@[leanto] def onMap (x : Map Nat Reason) : Nat := x.size
@[leanto] def onFunction (x : Nat → Nat) : Nat := x 1
@[leanto] def onTwo (x : Nat) (y : Reason) : Nat := x + onReason y

end Fixtures.Refuses
