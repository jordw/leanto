import tests.fixtures.small.FileMutantsTS
/-! FileMutantsTS.lean for a larger file, on its own because it takes a while. Accepted is `xs[i]` for `xs[i]!`, which is the
same to JavaScript. -/

/--
info: accepted:
! to : function Cluster_apply
-/
#guard_msgs in
#file_mutants Examples.Paxos.step Examples.Paxos.simulate Examples.Paxos.Cluster.agrees
