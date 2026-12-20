#!/usr/bin/env bash
# The canonical Raft and Paxos machines against the explorer's own machines:
#   bash tests/machine/canon.sh
# Lean runs the explorer's complete search and the machine's search at the
# same bounds and compares them (tests/machine/CanonRaft.lean, CanonPaxos.lean:
# they throw on any mismatch). Nothing here is typed by hand; the script only
# requires that both reports were printed.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-canon.XXXXXX)"; trap 'rm -rf "$d"' EXIT
(cd dev && lake build -q Examples.RaftMachine Examples.PaxosMachine)
for m in raft paxos; do
  f="CanonRaft.lean"; [ "$m" = paxos ] && f="CanonPaxos.lean"
  (cd dev && lake env lean "../tests/machine/$f") > "$d/$m.txt" 2> "$d/$m.err" \
    || { echo "FAIL: $m canonical machine differs from the explorer's"; cat "$d/$m.txt" "$d/$m.err"; exit 1; }
  grep -q "^$m canonical machine: " "$d/$m.txt" \
    || { echo "FAIL: $m: no report"; cat "$d/$m.txt" "$d/$m.err"; exit 1; }
  cat "$d/$m.txt"
done
