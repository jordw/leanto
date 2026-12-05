#!/bin/sh
# The assumption kit's checks (leanto-kit, docs/assumptions.md), run by
# bin/test after `lake build`; stdout is compared with tests/explore/kit.txt.
# Each `q` also fails the run if a verdict line changes.
set -eu
kit=dev/.lake/build/bin/leanto-kit
status=0
q() { # q <expected text on some line> <kit args...>
  want="$1"; shift
  echo "\$ leanto-kit $*"
  out="$("$kit" "$@" 2>/dev/null)"
  echo "$out"
  echo
  if ! echo "$out" | grep -qF -- "$want"; then
    echo "leanto-kit $*: expected a line with '$want'" >&2; status=1
  fi
}
q "forbidden misdelivery" raft list
# The matrix: declared and stronger sets hold; each weakening the explorer
# models breaks election safety, except losing the log (needs requests).
q "weaker: + loseVote              FAILS in 7" raft --restarts 1 --max-states 100000 report
# Losing the log on restart breaks state machine safety once entries commit.
q "VIOLATED: stateMachineSafety fails after 13 steps" raft --restarts 1 --requests 2 --allow loseLog violates stateMachineSafety
# Shortest runs for two weakenings, in full.
q "VIOLATED: electionSafety fails after 5 steps" raft --allow misdelivery violates electionSafety
q "VIOLATED: electionSafety fails after 7 steps" raft --restarts 1 --allow sendBeforeSync violates electionSafety
# A stronger network keeps the properties non-vacuous: a leader commits.
q "WITNESS: someCommitted holds" raft --forbid duplication,reordering --requests 1 --heartbeats 1 witness someCommitted
exit $status
