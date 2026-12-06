import Leanto
import Fixtures.HostStep

/-! Consuming entry points whose result holds one array in two places (or an
argument's array and an updated copy of it): the entry point must hand the
host arrays no two of its places share, since a later consuming call updates
the one it is passed in place. tests/{ts,go,rb,py,java}/…consumedup… drive
them with Lean's results from tests/vectors/HostStepDup.lean. -/

namespace Fixtures.HostStepDup

open Fixtures.HostStep (Log)

/-- Overwrite the first element (if any) with `e`: a set, which changes what
a slice sharing the array sees, in Go. -/
def setFirst (xs : Array Nat) (e : Nat) : Array Nat :=
  if xs.size > 0 then xs.set! 0 e else xs

/-- Overwrite the first element with `e` and append it: both a set and a
push. `0` changes nothing. -/
def bump (s : Log) (e : Nat) : Log :=
  if e == 0 then s else { s with log := (setFirst s.log e).push e, count := s.count + 1 }

/-- The new state, and its log again. -/
@[leanto] def stepDup (s : Log) (e : Nat) : Log × Array Nat :=
  let s' := bump s e
  (s', s'.log)

/-- The new state, and the log before the event. -/
@[leanto] def stepKeep (s : Log) (e : Nat) : Log × Array Nat :=
  (bump s e, s.log)

structure Two where
  a : Array Nat
  b : Array Nat

/-- One array in both fields. -/
@[leanto] def twin (t : Two) (e : Nat) : Two :=
  let xs := (setFirst t.a e).push e
  { a := xs, b := xs }

/-- Field `b` takes `a`'s array, `a` grows. -/
@[leanto] def shift (t : Two) (e : Nat) : Two :=
  { a := (setFirst t.a e).push e, b := t.a }

/-- Both states returned: the argument twice. -/
@[leanto] def pair (s : Log) (e : Nat) : Log × Log :=
  let s' := bump s e
  (s', s')

/-- `s` stepped, and `t`, which is not consumed (only read), handed back:
the host still holds `t`, so the result's copy must be its own. -/
@[leanto] def carry (s t : Log) (e : Nat) : Log × Log :=
  (bump s e, t)

end Fixtures.HostStepDup
