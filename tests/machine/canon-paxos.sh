#!/usr/bin/env bash
# The canonical Paxos machine against the explorer's own machine:
#   bash tests/machine/canon-paxos.sh
# Lean runs the explorer's complete search and the machine's search at the
# same bounds and compares them (tests/machine/CanonPaxos.lean: it throws on
# any mismatch). Nothing here is typed by hand; the script only requires
# that the report was printed. (The Raft half is tests/machine/canon-raft.sh;
# the two halves run in different lanes.)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-canon-paxos.XXXXXX)"; trap 'rm -rf "$d"' EXIT
dev_build Examples.PaxosMachine
(cd dev && lake env lean ../tests/machine/CanonPaxos.lean) > "$d/paxos.txt" 2> "$d/paxos.err" \
  || { echo "FAIL: paxos canonical machine differs from the explorer's"; cat "$d/paxos.txt" "$d/paxos.err"; exit 1; }
grep -q "^paxos canonical machine: " "$d/paxos.txt" \
  || { echo "FAIL: paxos: no report"; cat "$d/paxos.txt" "$d/paxos.err"; exit 1; }
cat "$d/paxos.txt"
