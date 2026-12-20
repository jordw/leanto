import Examples.RaftLogMachine

/-!
# Raft log with one heartbeat tick: Lean's own counts

The plain machine at `cfgLogH1` (74,698 states: the explorer's
complete run for this model, `tests/explore/explore.txt`) and the
tagged `raftLogHeartbeat` check, computed here by the parallel
search (`bfsPar`/`check`); `tests/machine/raftlog.sh` compares the
CLI's counts for `raftLogHeartbeat` against the line printed here.
Nothing expected is typed in the script.
-/

open Examples.RaftLogMachine in
def main : IO Unit := do
  let plain := (machineLog cfgLogH1 Examples.Raft.step false).bfsPar
  let red := raftLogHeartbeat.check "Examples.RaftLogMachine.raftLogHeartbeat"
  IO.println s!"plain={plain.visitedList.length} reduced={red.states} ok={red.ok}"
  IO.print red.text
