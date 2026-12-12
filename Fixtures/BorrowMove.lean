import Leanto

/-! Rust: a borrowed field of a parameter beside the parameter's last use in
one operator (`&i.others - leaving_of(i)`). The move cannot happen while the
borrow is an argument of the same call, so the last use must still clone
(or the call be bound first). Both shapes, and the nested one that already
compiled (the borrows finish in an inner subtraction before the move). -/

open Leanto

namespace Fixtures.BorrowMove

structure Cfg where
  minHosts : Nat
  deriving Repr

structure Inv where
  others : Nat
  othersOnDemand : Nat
  leaving : List Nat
  cfg : Cfg
  deriving Repr

def leavingOf (i : Inv) : Nat := i.leaving.length
def warmUpOf (i : Inv) : Nat := i.leaving.foldl (· + ·) 0

/-- `&i.others - leaving_of(i)`: the field borrow beside the move. -/
@[leanto] def unknownOf (i : Inv) (onDemand : Bool) : Nat :=
  if onDemand then i.others - i.othersOnDemand - leavingOf i else i.others - leavingOf i

/-- `&i.cfg.min_hosts - warm_up_of(i)`: a two-field path beside the move. -/
@[leanto] def wantWarm (i : Inv) : Nat :=
  if warmUpOf i < i.cfg.minHosts then i.cfg.minHosts - warmUpOf i else 0

/-- The move on the left, the borrow on the right: the call finishes first. -/
@[leanto] def leftMove (i : Inv) : Nat := leavingOf i + i.others

/-- A comparison: `&i.others < leaving_of(i)`. -/
@[leanto] def cmpMove (i : Inv) : Bool := i.others < leavingOf i

end Fixtures.BorrowMove
