#!/usr/bin/env bash
# The canonical Raft machine against the explorer's own machine:
#   bash tests/machine/canon-raft.sh
# Lean runs the explorer's complete search and the machine's search at the
# same bounds and compares them (tests/machine/CanonRaft.lean: it throws on
# any mismatch). Nothing here is typed by hand; the script only requires
# that the report was printed. (The Paxos half is tests/machine/canon-paxos.sh;
# the two halves run in different lanes.)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-canon-raft.XXXXXX)"; trap 'rm -rf "$d"' EXIT
dev_build Examples.RaftMachine
(cd dev && lake env lean ../tests/machine/CanonRaft.lean) > "$d/raft.txt" 2> "$d/raft.err" \
  || { echo "FAIL: raft canonical machine differs from the explorer's"; cat "$d/raft.txt" "$d/raft.err"; exit 1; }
grep -q "^raft canonical machine: " "$d/raft.txt" \
  || { echo "FAIL: raft: no report"; cat "$d/raft.txt" "$d/raft.err"; exit 1; }
cat "$d/raft.txt"
