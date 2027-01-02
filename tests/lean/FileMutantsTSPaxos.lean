import tests.fixtures.small.FileMutantsTS
/-! FileMutantsTS.lean for a larger file, on its own because it takes a while. -/

/-- info: accepted: -/
#guard_msgs in
#file_mutants Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
