import Probe.Common
/-! Generic code and nested Option at the host boundary (rw/happy-seal). -/
namespace Probe.Gen
open Probe

@[leanto] def lastOf {α : Type} (xs : List α) : Option α := xs.getLast?
@[leanto] structure Holder (α : Type) where
  v : Option α
  deriving Leanto.EncodeJson
@[leanto] def isSet {α : Type} (h : Holder α) : Bool := h.v.isSome
@[leanto] def lastOfOpts (xs : List (Option Nat)) : Option (Option Nat) := lastOf xs

def cases : List String :=
  [case "lastOfOpts" [j [(none : Option Nat)]] (lastOfOpts [none]),
   case "isSet.someNone" [] (isSet (Holder.mk (some (none : Option Nat))))]

#eval emit "Gen" cases
end Probe.Gen
