import Examples.Raft

/-! Conformance vectors for `Examples.Raft`: run the simulated cluster in Lean
for many seeds and print what each run did, as JSON (§3.5: naturals as
strings). The generated TypeScript must reproduce every run exactly.

Before printing, the safety properties are checked on more seeds than the
vectors cover, and the runs must actually elect leaders and commit entries;
otherwise this exits with an error (and `bin/test` fails). -/

open Lean Examples.Raft

def nat (n : Nat) : Json := .str (toString n)

def entryJson (e : Entry) : Json := .str s!"{e.term}:{e.cmd}"

def configs : List Config := [
  { size := 3, timeoutPct := 3, heartbeatPct := 10, clientPct := 8, crashPct := 0,
    partitionPct := 0, dropPct := 0, dupPct := 0 },
  { size := 5, timeoutPct := 3, heartbeatPct := 8, clientPct := 5, crashPct := 1,
    partitionPct := 1, dropPct := 10, dupPct := 5 },
  { size := 7, timeoutPct := 5, heartbeatPct := 6, clientPct := 6, crashPct := 2,
    partitionPct := 2, dropPct := 25, dupPct := 10 }]

def runJson (cfg : Config) (seed : UInt64) (steps : Nat) : Json :=
  let c := simulate cfg seed steps
  Json.mkObj [
    ("size", nat cfg.size), ("timeoutPct", nat cfg.timeoutPct),
    ("heartbeatPct", nat cfg.heartbeatPct), ("clientPct", nat cfg.clientPct),
    ("crashPct", nat cfg.crashPct), ("partitionPct", nat cfg.partitionPct),
    ("dropPct", nat cfg.dropPct), ("dupPct", nat cfg.dupPct),
    ("seed", nat seed.toNat), ("steps", nat steps),
    ("leaders", .arr (c.leaders.map fun (t, l) => Json.arr #[nat t, nat l]).toArray),
    ("terms", .arr (c.nodes.toList.map fun n => nat n.currentTerm).toArray),
    ("committed", .arr (c.nodes.toList.map fun n => Json.arr (n.committed.map entryJson)).toArray),
    ("logSizes", .arr (c.nodes.toList.map fun n => nat n.log.size).toArray),
    ("delivered", nat c.delivered), ("dropped", nat c.dropped),
    ("duplicated", nat c.duplicated), ("crashes", nat c.crashes),
    ("partitions", nat c.partitions), ("requests", nat c.requests),
    ("inflight", nat c.inflight.size), ("finalSeed", nat c.seed.toNat),
    ("electionSafety", .bool c.electionSafety), ("logMatching", .bool c.logMatching),
    ("stateMachineSafety", .bool c.stateMachineSafety),
    ("leaderCompleteness", .bool c.leaderCompleteness)]

def seedOf (s : Nat) : UInt64 := UInt64.ofNat (s * 2654435761 + 17)

def main : IO UInt32 := do
  -- the properties, on more seeds than the vectors
  let mut runs := 0
  let mut elected := 0
  let mut committed := 0
  for cfg in configs do
    for s in [0:100] do
      let c := simulate cfg (seedOf (1000 + s)) 1000
      runs := runs + 1
      unless c.electionSafety && c.logMatching && c.stateMachineSafety && c.leaderCompleteness do
        IO.eprintln s!"Raft: a safety property fails: size {cfg.size} seed {seedOf (1000 + s)}"
        return 1
      if !c.leaders.isEmpty then elected := elected + 1
      if c.nodes.any (·.commitIndex > 0) then committed := committed + 1
  IO.eprintln s!"Raft: {runs} runs safe, {elected} elected a leader, {committed} committed entries"
  if elected < runs || committed < runs * 9 / 10 then
    IO.eprintln "Raft: too few runs elect a leader or commit entries"
    return 1
  let vectors := configs.flatMap fun cfg => (List.range 30).flatMap fun s =>
    [40, 600].map fun steps => runJson cfg (seedOf s) steps
  IO.println (Json.arr vectors.toArray).pretty
  return 0
