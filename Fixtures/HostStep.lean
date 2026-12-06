import Leanto

/-! State machines the host drives one event at a time (`s = step(s, e)`):
TypeScript exports a consuming entry point (`stepConsume`, Leanto/Own.lean
"The boundary with host code") for each of these, which updates the state's
arrays in place. The shapes: an argument returned unchanged (`e = 0`), a
pair result, a constant array put in the state (which the entry point must
copy before a later call updates it), a bare array argument, and a nested
structure. tests/ts/consume.test.ts drives them with Lean's results from
tests/vectors/HostStep.lean; `perf.hostStep` (Fixtures/Perf.lean) times
`step`. -/

namespace Fixtures.HostStep

structure Log where
  log : Array Nat
  count : Nat

/-- Append event `e`; `0` changes nothing (the state comes back as it was). -/
@[leanto] def step (s : Log) (e : Nat) : Log :=
  if e == 0 then s else { s with log := s.log.push e, count := s.count + 1 }

/-- `step`, and the count before it: a pair. -/
@[leanto] def stepOut (s : Log) (e : Nat) : Log × Nat :=
  if e == 0 then (s, 0) else ({ s with log := s.log.push e, count := s.count + 1 }, s.count)

/-- What `stepReset` puts in the log on `0`: a constant array. -/
def seed : Array Nat := #[7, 7, 7]

/-- `0` resets the log to `seed`; another event overwrites an element and
is appended. -/
@[leanto] def stepReset (s : Log) (e : Nat) : Log :=
  if e == 0 then { s with log := seed, count := 0 }
  else { s with log := (s.log.set! (e % (s.log.size + 1)) e).push e, count := s.count + 1 }

/-- The array itself is the state. -/
@[leanto] def pushEvent (xs : Array Nat) (e : Nat) : Array Nat :=
  if e == 0 then xs else xs.push e

structure Outer where
  inner : Log
  name : String
  seen : List Nat

/-- A state inside a state, and a list. -/
@[leanto] def stepOuter (o : Outer) (e : Nat) : Outer :=
  { o with inner := step o.inner e, seen := o.seen ++ [e] }

/-- Not consuming: reads only, so no `…Consume` is generated. -/
@[leanto] def total (s : Log) : Nat := s.log.foldl (· + ·) 0

end Fixtures.HostStep
