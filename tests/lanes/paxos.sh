# Lane paxos: Paxos reduced by acceptor symmetry and the two-proposer
# agreement mutant (tests/machine/paxos-sym.sh), and Paxos with two proposers
# (paxos-two.sh). Split out of lane checks with lanes machines and raft.
. tests/lanes/lib.sh
side_by_side <<'STEPS'
machines: Paxos reduced by acceptor symmetry; two-proposer mutant fails agreement (tests/machine/paxos-sym.sh) | bash tests/machine/paxos-sym.sh
machines: Paxos agreement, 2 nodes, 2 proposers, 0 timeouts, compiled (tests/machine/paxos-two.sh) | bash tests/machine/paxos-two.sh
STEPS
