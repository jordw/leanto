import Examples.RaftLogMachine
import Std.Data.HashMap
import Std.Data.HashSet

/-!
Lean's own answers for `tests/machine/raftlog.sh`, run compiled
(`lake env lean --run`, as `tests/fixtures/small/Vectors.lean` is): at
`Examples.RaftLogMachine.cfgLog`, the explorer's complete search and
the plain machine's search are run and compared — `ofExplore` is
injective on the explorer's visited set, its image is exactly the
plain machine's visited set, and on every explorer-enabled input the
machine's (direct, canonical) step is `ofExplore` of the explorer's
step, lapses included (so no transition spec is broken on any
explorer transition either). It also checks `packetLeLog` against
`packetKey`'s order on the whole alphabet, and prints the plain and
explorer state counts. Every number is computed here; the script
compares the reduced count `leanto check` prints for `raftLog`
against the plain count printed here. The machine checks themselves (`raftLog` passing,
the no-up-to-date mutant failing with a lifted trace) are the CLI's,
run by the script.
-/

open Examples.RaftLogMachine

/-- The explorer's complete search at `cfgLog` (its own `events`, `step`
and `BEq`): every state it reaches, in discovery order. -/
def explorerVisited : IO (Array Examples.Explore.Raft.State) := do
  let init := Examples.Explore.Raft.State.init cfgLog
  let mut idx : Std.HashMap Examples.Explore.Raft.State Nat := {}
  let mut vis : Array Examples.Explore.Raft.State := #[]
  idx := idx.insert init 0
  vis := vis.push init
  let mut i := 0
  while i < vis.size do
    let s := vis[i]!
    for e in Examples.Explore.Raft.events cfgLog s do
      let s' := Examples.Explore.Raft.step Examples.Raft.step s e
      if !idx.contains s' then
        idx := idx.insert s' vis.size
        vis := vis.push s'
    i := i + 1
  return vis

/-- `ofExplore` with `sortPacketsLog` for `canonPackets` (the two agree
on every reachable explorer state, checked below; `packetLeOk` checks
the orders agree on the alphabet). The per-transition comparison uses
this form, whose canonicalisation is a sort, not a quadratic dedup. -/
def canonOfExplore (s : Examples.Explore.Raft.State) : Examples.RaftMachine.St :=
  Examples.RaftMachine.mkSt (s.nodes.toList.map Examples.RaftMachine.cnodeOf)
    (sortPacketsLog s.sent) s.timeouts s.heartbeats s.requests s.restarts
    (Examples.RaftMachine.canonElections s.elections)

def main : IO Unit := do
  let cfg := cfgLog
  let inputs := inputsLog cfg
  -- `packetLeLog` is `packetKey`'s order on the whole alphabet.
  let ps := alphabetLog cfg
  let packetLeOk := ps.all fun a => ps.all fun b =>
    packetLeLog a b ==
      natListLeLog (Examples.RaftMachine.packetKey a) (Examples.RaftMachine.packetKey b)
  -- The plain search and the explorer's, at the same bounds.
  let plain := raftLogPlain.bfs
  let vis ← explorerVisited
  let mut agree := packetLeOk && plain.failure.isNone
  let mut image : Std.HashSet Examples.RaftMachine.St := {}
  for s in vis do
    image := image.insert (Examples.RaftMachine.ofExplore s)
    unless canonOfExplore s == Examples.RaftMachine.ofExplore s do agree := false
  let plainSet : Std.HashSet Examples.RaftMachine.St := plain.visited
  agree := agree && image.size == vis.size && plainSet.size == image.size
  for c in image do if !plainSet.contains c then agree := false
  let mut transitionsChecked := 0
  for s in vis do
    let c := Examples.RaftMachine.ofExplore s
    for e in Examples.Explore.Raft.events cfg s do
      unless inputs.contains e do agree := false
      match stepLog cfg Examples.Raft.step c e with
      | some c' =>
        unless c' == canonOfExplore
            (Examples.Explore.Raft.step Examples.Raft.step s e) do agree := false
      | none => agree := false
      transitionsChecked := transitionsChecked + 1
  IO.println (s!"plain={plain.visitedList.length} explorer={vis.size} " ++
    s!"agree={agree} transitionsChecked={transitionsChecked} " ++
    s!"packetLeOk={packetLeOk} inputs={inputs.length}")
