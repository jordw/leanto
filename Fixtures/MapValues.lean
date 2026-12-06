import Leanto
import Std.Data.HashMap

/-! Arrays held in `HashMap` values (samples/TypeScript FRICTION #6: a
room's bookings, in a map of rooms). `book` reads a value (`m[k]?`),
updates its array and inserts it back under the same key: the shape an
in-place update of map values would serve (not done: docs/findings.md,
"Arrays in map values"). The must-not-alias shapes keep the old value's
array or the old map, put the grown value under another key, or one value
under two keys, where an update in place would change what they hold.
tests/*/map_values*, tests/*/mapvalues* (every language) drive them from
host code, keeping what each call hands out, and compare with Lean's
results from tests/vectors/MapValues.lean. -/

namespace Fixtures.MapValues

structure Room where
  cap : Nat
  log : Array Nat

structure State where
  rooms : Std.HashMap Nat Room
  n : Nat

/-- Book `x` in room `k`: the room's log, read out of the map and inserted
back under `k`, grows in place when the state is consumed. -/
@[leanto] def book (s : State) (k x : Nat) : State :=
  match s.rooms[k]? with
  | none => { s with rooms := s.rooms.insert k { cap := 1, log := #[x] }, n := s.n + 1 }
  | some r => { s with rooms := s.rooms.insert k { r with log := r.log.push x }, n := s.n + 1 }

/-- `book`, and the room's log before it (kept by the host). -/
@[leanto] def bookPeek (s : State) (k x : Nat) : State × Array Nat :=
  match s.rooms[k]? with
  | none => (book s k x, #[])
  | some r => ({ s with rooms := s.rooms.insert k { r with log := r.log.push x } }, r.log)

/-- Room `k`'s log grown, put under `j` too: `k` keeps its old log. -/
@[leanto] def copyTo (s : State) (k j x : Nat) : State :=
  match s.rooms[k]? with
  | none => s
  | some r => { s with rooms := s.rooms.insert j { r with log := r.log.push x } }

/-- `book`, and the map before it. -/
@[leanto] def bookKeep (s : State) (k x : Nat) : State × Std.HashMap Nat Room :=
  (book s k x, s.rooms)

/-- One room in two keys: a later `book` of one must leave the other. -/
@[leanto] def twin (s : State) (k j : Nat) : State :=
  let r : Room := { cap := 2, log := #[k, j] }
  { s with rooms := (s.rooms.insert k r).insert j r }

/-- An event: book, copy to another room, twin. -/
inductive Ev where
  | book (k x : Nat)
  | copyTo (k j x : Nat)
  | twin (k j : Nat)

/-- No rooms. -/
@[leanto] def init : State := { rooms := {}, n := 0 }

/-- An event from numbers (for host code): `0` book `k` `x`, `1` copy `k`
to `j` with `x`, else twin `k` `j`. -/
@[leanto] def mkEv (tag k j x : Nat) : Ev :=
  match tag with
  | 0 => .book k x
  | 1 => .copyTo k j x
  | _ => .twin k j

@[leanto] def step (s : State) : Ev → State
  | .book k x => book s k x
  | .copyTo k j x => copyTo s k j x
  | .twin k j => twin s k j

/-- The rooms `0` to `4` as `(key, log)` pairs, for comparing. -/
@[leanto] def dump (s : State) : List (Nat × List Nat) :=
  (List.range 5).filterMap fun k => s.rooms[k]?.map fun r => (k, r.log.toList)

/-- `dump` of a map of rooms (`bookKeep`'s). -/
@[leanto] def dumpMap (m : Std.HashMap Nat Room) : List (Nat × List Nat) := dump { rooms := m, n := 0 }

/-- A batch, in Lean: the fold the host's loop stands for. -/
@[leanto] def run (s : State) (es : List Ev) : State := es.foldl step s

end Fixtures.MapValues
