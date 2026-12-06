import Lean.Data.Json
import Fixtures.HostStep

/-! Conformance vectors for state machines the host drives one event at a
time (`Fixtures.HostStep`): for each sequence of events, Lean's final state
of every step function folded over it (and `stepOut`'s outputs).
tests/ts/consume.test.ts drives the consuming entry points (`stepConsume`)
and the plain functions from host code and compares. -/

open Lean Fixtures.HostStep

def nats (xs : List Nat) : Json := .arr (xs.map fun n => .str (toString n)).toArray

def logJ (s : Log) : Json := Json.mkObj [("log", nats s.log.toList), ("count", .str (toString s.count))]

def init : Log := { log := #[], count := 0 }

def case (es : List Nat) : Json :=
  let (o, outs) := es.foldl (fun (s, acc) e => let (s', x) := stepOut s e; (s', acc ++ [x])) (init, [])
  let outer := es.foldl stepOuter { inner := init, name := "o", seen := [] }
  Json.mkObj [
    ("events", nats es),
    ("step", logJ (es.foldl step init)),
    ("stepOut", logJ o), ("outs", nats outs),
    ("stepReset", logJ (es.foldl stepReset init)),
    ("pushEvent", nats (es.foldl pushEvent #[]).toList),
    ("stepOuter", Json.mkObj [("inner", logJ outer.inner), ("name", .str outer.name), ("seen", nats outer.seen)]),
    ("total", .str (toString (total (es.foldl step init))))]

def events : List (List Nat) :=
  [[], [0], [1, 2, 3], [0, 0, 5, 0, 6], [3, 0, 4, 1, 0, 0, 9, 2], (List.range 40).map (· % 7),
   (List.range 25).map fun i => (i * 13) % 11]

def main : IO Unit :=
  IO.println ("[\n" ++ ",\n".intercalate (events.map fun es => (case es).compress) ++ "\n]")
