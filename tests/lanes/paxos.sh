# Lane paxos: Paxos reduced by acceptor symmetry and the two-proposer
# agreement mutant (tests/machine/paxos-sym.sh). Split out of lane checks
# (with lanes machines and raft) so the machine tests run in parallel; at
# about 700s measured on the build machine with paxosSym41 tagged, this one step is the slowest machine
# test, so the lane holds it alone.
. tests/lanes/lib.sh
step "machines: Paxos reduced by acceptor symmetry; two-proposer mutant fails agreement (tests/machine/paxos-sym.sh)"
bash tests/machine/paxos-sym.sh
step "machines: Paxos agreement, 2 nodes, 2 proposers, 0 timeouts, compiled (tests/machine/paxos-two.sh)"
bash tests/machine/paxos-two.sh
