import Probe.Common
import Std.Data.HashMap
/-! Functions for the microbenchmarks in audit/ts/perf.test.ts. -/
namespace Probe.Perf
open Probe Std

@[leanto] structure St where
  log : Array Nat
  n : Nat

/-- One event of a state machine that host code drives: `s := step s e`. -/
@[leanto] def step (s : St) (e : Nat) : St := { s with log := s.log.push e, n := s.n + 1 }
/-- The same loop inside Lean: in place after one copy. -/
@[leanto] def steps (s : St) (k : Nat) : St := Id.run do
  let mut s := s
  for i in [0:k] do s := step s i
  return s

/-- One update of a counter map that host code drives. -/
@[leanto] def bump (m : HashMap Nat Nat) (k : Nat) : HashMap Nat Nat := m.insert k (m.getD k 0 + 1)
@[leanto] def bumps (m : HashMap Nat Nat) (k : Nat) : HashMap Nat Nat := Id.run do
  let mut m := m
  for i in [0:k] do m := m.insert (i % 10) i
  return m
@[leanto] def count (m : HashMap Nat Nat) (k : Nat) : Nat := m.getD k 0

@[leanto] structure Pt where
  x : Nat
  y : Nat
  deriving BEq, Hashable

/-- A map with structure keys built in a loop, then probed. -/
@[leanto] def ptMap (k : Nat) : Nat := Id.run do
  let mut m : HashMap Pt Nat := {}
  for i in [0:k] do m := m.insert ⟨i, i + 1⟩ i
  let mut s := 0
  for i in [0:k] do s := s + m.getD ⟨i, i + 1⟩ 0
  return s
@[leanto] def natMap (k : Nat) : Nat := Id.run do
  let mut m : HashMap Nat Nat := {}
  for i in [0:k] do m := m.insert i i
  let mut s := 0
  for i in [0:k] do s := s + m.getD i 0
  return s

/-- A string search (rw/rustic-crow): the byte offset of `p` in `s`. -/
@[leanto] def findAt (s p : String) : Nat := (s.find p).offset.byteIdx

/-- Lean's own time for `findAt` on the worst case of a naive search
(`é` then `a`×n, searching `a`×m then `b`), written to expected/PerfLean.jsonl. -/
def timeFind (n m : Nat) : IO Nat := do
  let s := "é" ++ String.ofList (List.replicate n 'a')
  let p := String.ofList (List.replicate m 'a') ++ "b"
  let t0 ← IO.monoNanosNow
  let r := findAt s p
  let t1 ← IO.monoNanosNow
  return (if r == 12345678 then 0 else (t1 - t0) / 1000)

#eval do
  let mut lines := []
  for n in [20000, 40000, 80000] do
    let us ← timeFind n (n / 4)
    lines := lines ++ [case "findAt.lean.us" [j n, j (n / 4)] us]
  emit "PerfLean" lines
end Probe.Perf
