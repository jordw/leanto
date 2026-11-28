import Examples.Paxos

/-! Conformance vectors for `Examples.Paxos`: run the simulated cluster in Lean
for many seeds and print what each run decided, as JSON (§3.5: naturals as
strings). The generated TypeScript must reproduce every run exactly. -/

open Lean Examples.Paxos

def nat (n : Nat) : Json := .str (toString n)

def runJson (cfg : Config) (seed : UInt64) (steps : Nat) : Json :=
  let c := simulate cfg seed steps
  Json.mkObj [
    ("size", nat cfg.size), ("dropPct", nat cfg.dropPct), ("timeoutPct", nat cfg.timeoutPct),
    ("seed", nat seed.toNat), ("steps", nat steps),
    ("chosen", .arr (c.chosen.map fun | some v => .str v | none => .null).toArray),
    ("agrees", .bool c.agrees), ("delivered", nat c.delivered), ("dropped", nat c.dropped),
    ("inflight", nat c.inflight.length), ("finalSeed", nat c.seed.toNat),
    ("ballots", .arr (c.nodes.toList.map fun n => nat n.ballot.round).toArray)]

def main : IO Unit := do
  let cfgs : List Config := [
    { size := 3, dropPct := 0, timeoutPct := 2 },
    { size := 5, dropPct := 10, timeoutPct := 5 },
    { size := 7, dropPct := 30, timeoutPct := 10 }]
  let runs := cfgs.flatMap fun cfg => (List.range 40).flatMap fun s =>
    [20, 300].map fun steps => runJson cfg (UInt64.ofNat (s * 2654435761 + 17)) steps
  IO.println (Json.arr runs.toArray).pretty
