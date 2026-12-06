import Lean.Data.Json
import Fixtures.HostStepDup

/-! Conformance vectors for consuming entry points whose result holds one
array in two places (`Fixtures.HostStepDup`): for each sequence of events,
Lean's final values of every function folded over it, and, for the ones
returning a pair, every array the host was handed on the way (each must
stay as Lean says while later consuming calls run). -/

open Lean Fixtures.HostStep Fixtures.HostStepDup

def nats (xs : Array Nat) : Json := .arr (xs.map fun n => .str (toString n))

def logJ (s : Log) : Json := Json.mkObj [("log", nats s.log), ("count", .str (toString s.count))]

def twoJ (t : Two) : Json := Json.mkObj [("a", nats t.a), ("b", nats t.b)]

def init : Log := { log := #[], count := 0 }

/-- The host's `t` for `carry`, which it keeps. -/
def held : Log := { log := #[1, 2], count := 2 }

def case (es : List Nat) : Json :=
  let (d, ds) := es.foldl (fun (s, acc) e => let (s', x) := stepDup s e; (s', acc.push (nats x))) (init, #[])
  let (k, ks) := es.foldl (fun (s, acc) e => let (s', x) := stepKeep s e; (s', acc.push (nats x))) (init, #[])
  let (p, ps) := es.foldl (fun (s, acc) e => let (s', x) := pair s e; (s', acc.push (logJ x))) (init, #[])
  Json.mkObj [
    ("events", nats es.toArray),
    ("stepDup", logJ d), ("dups", .arr ds),
    ("stepKeep", logJ k), ("keeps", .arr ks),
    ("pair", logJ p), ("pairs", .arr ps),
    ("twin", twoJ (es.foldl twin { a := #[], b := #[] })),
    ("shift", twoJ (es.foldl shift { a := #[], b := #[] })),
    -- `carry`'s second result, reset-stepped with 9 (by a consuming call: it sets an element, in the
    -- host), and the host's `t` after all that
    ("carry", logJ (es.foldl (fun s e => (carry s held e).1) init)),
    ("carried", logJ (Fixtures.HostStep.stepReset (carry init held 1).2 9)),
    ("held", logJ held)]

def events : List (List Nat) :=
  [[], [0], [1, 2, 3], [0, 0, 5, 0, 6], [3, 0, 4, 1, 0, 0, 9, 2], (List.range 20).map (· % 7)]

def main : IO Unit :=
  IO.println ("[\n" ++ ",\n".intercalate (events.map fun es => (case es).compress) ++ "\n]")
