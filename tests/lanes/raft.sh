# Lane raft: the Raft machines under `leanto check` (tests/machine/raft.sh,
# raftlive.sh), the canonical Raft machine against the explorer's
# (canon-raft.sh), and Raft log replication under symmetry reduction
# (raftlog.sh). Split out of lane checks with lanes
# machines and paxos.
. tests/lanes/lib.sh
side_by_side <<'STEPS'
machines: Raft log replication, symmetry-reduced; no-up-to-date voter mutant fails (tests/machine/raftlog.sh) | bash tests/machine/raftlog.sh
machines: Raft leader-election liveness under per-packet fairness (tests/machine/raftlive.sh) | bash tests/machine/raftlive.sh
machines: Raft leader election, 3 nodes, 2 timeouts (tests/machine/raft.sh) | bash tests/machine/raft.sh
machines: canonical Raft machine against the explorer's, exhaustively (tests/machine/canon-raft.sh) | bash tests/machine/canon-raft.sh
STEPS
