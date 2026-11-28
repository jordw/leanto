import Examples.ORSet

/-! Conformance vectors for `Examples.ORSet`: Lean runs clusters of 1 to 4
replicas through seeded random sequences of adds, removes and merges (some
naming missing replicas, some ending with every replica merging every other
one) and records each replica's element set (sorted), clock, and the sizes
of its two tag sets. JSON as in §3.5: numbers are decimal strings. Every
language's test suite replays the operations and must end with the same
sets. -/

open Lean Examples.ORSet

def nat (n : Nat) : Json := .str (toString n)

def elems : Array String := #["a", "b", "c", "d", "", "é", "𝄞"]

/-- A linear congruential generator (Knuth's MMIX constants). -/
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def pick (s : UInt64) (k : Nat) : Nat := (s >>> 33).toNat % k

/-- `len` random operations on `n` replicas (ids up to `n`, one past the end). -/
def randomOps (n len : Nat) (seed : UInt64) : List Op := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:len] do
    s := next s
    let kind := pick s 10
    s := next s
    let i := pick s (n + 1)
    s := next s
    let j := pick s (n + 1)
    s := next s
    let e := elems[pick s elems.size]!
    out := out.push (if kind < 4 then .add i e else if kind < 7 then .remove i e else .merge i j)
  return out.toList

/-- Every replica merges every other one, twice round. -/
def exchange (n : Nat) : List Op :=
  let pairs := (List.range n).flatMap fun i => (List.range n).map fun j => Op.merge i j
  pairs ++ pairs

def opJson : Op → Json
  | .add i e => Json.mkObj [("op", "add"), ("replica", nat i), ("elem", .str e)]
  | .remove i e => Json.mkObj [("op", "remove"), ("replica", nat i), ("elem", .str e)]
  | .merge i j => Json.mkObj [("op", "merge"), ("dst", nat i), ("src", nat j)]

def sorted (s : Std.HashSet String) : List String := s.toList.mergeSort (decide <| · ≤ ·)

def replicaJson (r : Replica) : Json :=
  Json.mkObj [("elements", .arr ((sorted r.state.elements).map Json.str).toArray), ("clock", nat r.clock),
    ("adds", nat r.state.adds.size), ("removed", nat r.state.removed.size)]

def main : IO Unit := do
  let mut runs := #[]
  let mut k := 0
  for n in [1, 2, 3, 4] do
    for len in [0, 1, 5, 20, 60] do
      for full in [false, true] do
        for r in [0:3] do
          k := k + 1
          let ops := randomOps n len (UInt64.ofNat (k * 2654435761 + r))
          let ops := if full then ops ++ exchange n else ops
          let rs := run n ops
          -- the CRDT's promise, checked here on Lean's own runs
          if full && !(rs.toList.all fun r => sorted r.state.elements == sorted (rs[0]?.map (·.state.elements) |>.getD {})) then
            throw (IO.userError s!"run {k} did not converge")
          runs := runs.push (Json.mkObj [("n", nat n), ("ops", .arr (ops.map opJson).toArray),
            ("replicas", .arr (rs.map replicaJson))])
  IO.println (Json.arr runs).pretty
