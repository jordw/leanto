import Leanto
import Std.Data.HashMap

/-! `Leanto.Nat53` and `Leanto.Int53` (Leanto/Bounded.lean): the host's plain
numbers. Every operation is replayed on edge values by `Fixtures.Cases`
(`n53`, `i53`); `Lease` is a typical use: a start time and a duration. -/

open Leanto

namespace Fixtures.Bounded

/-- A lease: when it started (ms since the epoch) and how long it lasts. -/
@[leanto] structure Lease where
  leaseFrom : Int53
  leaseMs : Nat53

@[leanto] def Lease.endsAt (l : Lease) : Int53 := l.leaseFrom + l.leaseMs.toInt53

@[leanto] def Lease.live (l : Lease) (now : Int53) : Bool := l.leaseFrom ≤ now && now < l.endsAt

/-- Per holder, how long its lease lasts. -/
@[leanto] def totalMs (leases : Std.HashMap String Nat53) (holders : List String) : Nat53 :=
  holders.foldl (fun acc h => acc + leases.getD h 0) 0

/-- Every `Nat53` operation on `a` and `b`, written out. -/
@[leanto] def n53Ops (a b : Nat53) : String :=
  s!"add={(a + b).val} sub={(a - b).val} mul={(a * b).val} div={(a / b).val} mod={(a % b).val} " ++
  s!"min={(min a b).val} max={(max a b).val} lt={decide (a < b)} le={decide (a ≤ b)} eq={a == b} " ++
  s!"ne={decide (a ≠ b)} toInt53={a.toInt53.val} succ={(a + 1).val} pred={(a - 1).val}"

/-- Every `Int53` operation on `a` and `b`, written out. -/
@[leanto] def i53Ops (a b : Int53) : String :=
  s!"add={(a + b).val} sub={(a - b).val} mul={(a * b).val} div={(a / b).val} mod={(a % b).val} " ++
  s!"neg={(-a).val} min={(min a b).val} max={(max a b).val} lt={decide (a < b)} le={decide (a ≤ b)} " ++
  s!"eq={a == b} toNat53={a.toNat53.val} succ={(a + 1).val} pred={(a - 1).val}"

end Fixtures.Bounded
