#!/bin/sh
# The explorer's checks (run by bin/test inside the dev container, after
# `lake build`). Prints every answer and trace to stdout, which bin/test
# compares with tests/explore/explore.txt; timings and states/s go to stderr.
# Each `q` also fails the run if a verdict changes, so `bin/test
# --update` cannot quietly accept, say, a lost counterexample.
# Bounds are small so this takes seconds; docs/design.md §5 has bigger ones.
set -eu
leanto=dev/.lake/build/bin/leanto-explore
status=0
q() { # q <expected verdict prefix> <explore args...>
  want="$1"; shift
  echo "\$ leanto-explore $*"
  out="$("$leanto" "$@")"
  echo "$out"
  echo
  verdict="$(echo "$out" | sed -n 2p)"
  case "$verdict" in
    "$want"*) ;;
    *) echo "leanto-explore $*: expected '$want...', got '$verdict'" >&2; status=1 ;;
  esac
}

# Real Paxos: no agreement violation. 2 nodes: every reachable state.
q "no violation of agreement found" paxos --nodes 2 violates agreement
# 3 nodes, 1 proposer: every reachable state. 2 proposers: runs up to 12 steps.
q "no violation of agreement found" paxos --proposers 1 violates agreement
q "no violation of agreement found" paxos --depth 12 violates agreement
q "no violation of stableAgreement found" paxos --nodes 2 violates stableAgreement
# Liveness sanity: the properties are not vacuous.
q "WITNESS: someDecided holds after 9 steps" paxos witness someDecided
# docs/findings.md: within the bound, agreement and stableAgreement coincide on Paxos.
q "no difference between agreement and stableAgreement" paxos --nodes 2 differ agreement stableAgreement

# Mutants: the explorer must find the bug, with a shortest run.
q "VIOLATED: agreement fails after 18 steps" paxos-own-value --nodes 2 violates agreement
q "VIOLATED: agreement fails after 18 steps" paxos-ignore-promise --nodes 2 violates agreement
# On a broken protocol the two properties do differ, in one direction only.
q "DIFFER: a run of 18 steps satisfies stableAgreement but violates agreement" \
  paxos-own-value --nodes 2 differ agreement stableAgreement

# Scenarios: a possible and an impossible event sequence.
q "POSSIBLE" paxos --nodes 2 --proposers 1 scenario "n0 proposes v0" \
  "deliver n0→n0 prepare 1.0" "deliver n0→n1 prepare 1.0" \
  "deliver n0→n0 promise 1.0 (accepted -)" "deliver n1→n0 promise 1.0 (accepted -)" \
  "deliver n0→n0 accept 1.0 v0" "deliver n0→n0 accepted 1.0" \
  "deliver n0→n1 accept 1.0 v0" "deliver n1→n0 accepted 1.0"
q "IMPOSSIBLE: step 2" paxos --nodes 2 scenario "n0 proposes v0" "deliver n0→n1 accept 1.0 v0"

# Raft (3 nodes): every reachable state within the budgets.
q "no violation of electionSafety found" raft violates electionSafety
q "no violation of stateMachineSafety found" raft --requests 1 --heartbeats 1 violates stateMachineSafety
q "WITNESS: someCommitted holds after 6 steps" raft --requests 1 --heartbeats 1 witness someCommitted
q "VIOLATED: electionSafety fails after 6 steps" raft-forgetful-vote violates electionSafety

# The JSON form (time zeroed).
echo "\$ leanto-explore paxos --nodes 2 --json witness someDecided"
# (not a pipe: sh has no pipefail, so it would hide the explorer failing)
out="$("$leanto" paxos --nodes 2 --json witness someDecided)"
echo "$out" | sed 's/"ms":[0-9]*/"ms":0/'
# --max-states counts the states kept: at exactly the reachable count the
# search is complete and drops nothing; at 0 it keeps nothing (not even an
# initial state), and says states were dropped.
lim() { # lim <max-states> <expected "complete":…,"truncated":…>
  echo "\$ leanto-explore paxos --nodes 2 --max-states $1 --json violates agreement"
  out="$("$leanto" paxos --nodes 2 --max-states "$1" --json violates agreement)"
  echo "$out" | sed 's/"ms":[0-9]*/"ms":0/'
  case "$out" in
    *"$2"*) ;;
    *) echo "leanto-explore --max-states $1: expected $2" >&2; status=1 ;;
  esac
}
lim 49696 '"complete":true,"depth":24,"ms":'
lim 49695 '"truncated":true'
lim 0 '"states":0,"transitions":0,"truncated":true'
exit $status
