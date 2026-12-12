#!/bin/sh
# The explorer's checks (run by bin/test inside the dev container, after
# `lake build`): the example models compiled (leanto-explore) and through
# `leanto explore`, and a host project's own model (tests/host/Shop/Stock.lean).
# Prints every answer and trace to stdout, which bin/test compares with tests/explore/explore.txt; timings and states/s go to stderr.
# Each `q` also fails the run if a verdict changes, so `bin/test
# --update` cannot quietly accept, say, a lost counterexample.
# Bounds are small so this takes seconds; docs/design.md §5 has bigger ones.
set -eu
leanto="$(pwd)/dev/.lake/build/bin/leanto-explore"
status=0
q() { # q <expected verdict prefix> <leanto-explore args...> (or a command)
  want="$1"; shift
  case "$1" in
    lake) echo "\$ $*"; out="$("$@")" ;;
    *) echo "\$ leanto-explore $*"; out="$("$leanto" "$@")" ;;
  esac
  echo "$out"
  echo
  verdict="$(echo "$out" | sed -n 2p)"
  case "$verdict" in
    "$want"*) ;;
    *) echo "$*: expected '$want...', got '$verdict'" >&2; status=1 ;;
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
# docs/archive/findings-2026-11-27_2026-12-06.md: within the bound, agreement and stableAgreement coincide on Paxos.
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

# `check` (the default query): every invariant and transition property
# holds, every reachable one is reached; exit 1 otherwise.
c() { # c <expected exit code> <expected verdict prefix> <command...>
  code="$1"; want="$2"; shift 2
  echo "\$ $*" | sed "s|$leanto|leanto-explore|"
  set +e; out="$("$@")"; got=$?; set -e
  echo "$out"
  echo "(exit $got)"
  echo
  verdict="$(echo "$out" | sed -n 2p)"
  case "$verdict" in
    "$want"*) ;;
    *) echo "$*: expected '$want...', got '$verdict'" >&2; status=1 ;;
  esac
  if [ "$got" != "$code" ]; then echo "$*: expected exit $code, got $got" >&2; status=1; fi
}
c 0 "OK: all 3 properties hold" "$leanto" paxos --nodes 2 check
# (at the default bounds no client request is sent, so nothing can be
# committed: `check` reports someCommitted unreachable)
c 1 "FAILED: 2 of 5 properties" "$leanto" raft-forgetful-vote
# The same models through `leanto explore`, which imports the module and
# runs the model in Lean's interpreter (here in leanto's dev package).
cd dev
c 0 "OK: all 3 properties hold" lake exe leanto explore Examples.Explore.Paxos --nodes 2 --proposers 1
# the fingerprint 0 is not the fingerprint 1 (a bare Nat state: hash 0 = 0):
# fingerprints and --exact find the same violation, after 2 steps (the old
# set merged states 0 and 1, so state 2 was never reached)
c 1 "FAILED: 1 of 1 properties" lake exe leanto explore Fixtures.ExploreFingerprint natCounter
c 1 "FAILED: 1 of 1 properties" lake exe leanto explore Fixtures.ExploreFingerprint natCounter --exact
cd ..

# A model in a host project (tests/host/Shop/Stock.lean: stock reservations
# with a seeded check-then-act race): `lake exe leanto explore` run there,
# and the host's own compiled explorer, which must print the same.
cd tests/host
lake build -q Shop shop-explore
echo "\$ lake exe leanto explore Shop.Stock"
lake exe leanto explore Shop.Stock
echo
c 1 "FAILED: 2 of 4 properties" lake exe leanto explore Shop.Stock orders
c 0 "OK: all 4 properties hold" lake exe leanto explore Shop.Stock orders-atomic --orders 3
# symmetry reduction (`canon`): fewer states, the same answer
c 0 "OK: all 4 properties hold" lake exe leanto explore Shop.Stock orders-atomic --orders 4 --stock 3 --qty 1
c 0 "OK: all 4 properties hold" lake exe leanto explore Shop.Stock orders-atomic --orders 4 --stock 3 --qty 1 --no-symmetry
# a model named by its declaration; a scenario
q "POSSIBLE" lake exe leanto explore Shop.Stock.orders scenario "check 0" "check 1" "take 0" "take 1"
q "IMPOSSIBLE: step 2" lake exe leanto explore Shop.Stock.orders scenario "check 0" "take 1"
# compiled and interpreted agree
for args in "orders --orders 3 violates noOversell" "orders-atomic --orders 3 --exact"; do
  # shellcheck disable=SC2086
  a="$(lake exe leanto explore Shop.Stock $args 2>/dev/null || true)"
  # shellcheck disable=SC2086
  b="$(lake exe shop-explore $args 2>/dev/null || true)"
  if [ "$a" != "$b" ]; then echo "leanto explore and shop-explore differ on: $args" >&2; status=1; fi
done
cd ../..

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
lim 0 '"states":0,"timedOut":false,"transitions":0,"truncated":true'
exit $status
