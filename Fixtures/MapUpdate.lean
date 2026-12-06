import Std.Data.HashMap

/-! An array inside a map, appended to (samples/Rust friction, entries 4
and 5). Rust copied the whole map on every `m.insert k ((m.getD k #[]).push
x)` (the receiver was cloned before the argument that reads it ran) and the
array on every `m.alter`/`m.modify` (the runtime cloned the value out of the
map): 100k calls took 16.8 s against Lean's 7 ms. Timed as
`perf.mapGetDInsert`, `perf.mapAlterPush` and `perf.mapModifyPush`
(Fixtures/Perf.lean), replayed at small `n` as `perf.*`
(tests/vectors/Cases.lean). -/

namespace Fixtures.MapUpdate
open Std

structure Idx where
  m : HashMap Nat (Array Nat)
  n : Nat

def addInsert (s : Idx) (k v : Nat) : Idx :=
  { s with m := s.m.insert k ((s.m.getD k #[]).push v), n := s.n + 1 }

def addAlter (s : Idx) (k v : Nat) : Idx :=
  { s with m := s.m.alter k (fun o => some ((o.getD #[]).push v)), n := s.n + 1 }

def addModify (s : Idx) (k v : Nat) : Idx :=
  { s with m := s.m.modify k (·.push v), n := s.n + 1 }

/-- A checksum of the index after `n` updates by `add`, with keys `i % keys`. -/
def check (add : Idx → Nat → Nat → Idx) (keys n : Nat) : Nat :=
  let s := (List.range n).foldl (fun s i => add s (i % keys) i) { m := {}, n := 0 }
  s.n + s.m.size + (List.range keys).foldl (fun acc k => acc + (s.m.getD k #[]).size * (k + 1)) 0

/-- `perf.mapGetDInsert`: a new key every time, so the map grows to `n`
(a copy of the map per call is quadratic). `perf.mapAlterPush` and
`perf.mapModifyPush`: 4 keys, so each array grows to `n / 4` (a copy of the
array per call is quadratic). -/
def run (w : String) (n : Nat) : Nat :=
  match w with
  | "mapGetDInsert" => check addInsert (n + 1) n
  | "mapAlterPush" => check addAlter 4 n
  | "mapModifyPush" =>
    let s0 : Idx := { m := (List.range 4).foldl (fun m k => m.insert k #[]) {}, n := 0 }
    let s := (List.range n).foldl (fun s i => addModify s (i % 4) i) s0
    s.n + (List.range 4).foldl (fun acc k => acc + (s.m.getD k #[]).size * (k + 1)) 0
  | _ => 0

end Fixtures.MapUpdate
