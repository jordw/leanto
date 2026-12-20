# Lane paxos: Paxos reduced by acceptor symmetry and the two-proposer
# agreement mutant (tests/machine/paxos-sym.sh). Split out of lane checks
# (with lanes machines and raft) so the machine tests run in parallel; at
# about 360s measured from checks.log this one step is the slowest machine
# test, so the lane holds it alone.
. tests/lanes/lib.sh
step "machines: Paxos reduced by acceptor symmetry; two-proposer mutant fails agreement (tests/machine/paxos-sym.sh)"
bash tests/machine/paxos-sym.sh
