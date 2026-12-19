import Examples.RaftMachine

/-!
Lean's own answer for `tests/machine/raft.sh`: `Machine.check` on the Raft
election machine, printed raw (the same search and certificate re-checks
`leanto check` runs). The script compares the CLI's stdout with it.
-/

#eval IO.print (Examples.RaftMachine.raftElection.check "Examples.RaftMachine.raftElection").text
