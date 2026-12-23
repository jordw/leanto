#!/usr/bin/env bash
# Paxos machine (Examples/PaxosMachine.lean) under `leanto check`:
#   bash tests/machine/paxos.sh
# Exit 0, and stdout is exactly what Lean itself prints for the same check
# (tests/machine/PaxosAnswers.lean): states, transitions and the verdict are
# never typed here. A failing invariant would exit 1 with its trace.
# (tests/machine/canon-paxos.sh compares this machine with its model,
# Examples.Model.Paxos, state by state.)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-paxos.XXXXXX)"; trap 'rm -rf "$d"' EXIT
dev_build Examples.PaxosMachine
(cd dev && lake env lean ../tests/machine/PaxosAnswers.lean) > "$d/lean.txt"
if leanto --root .. check Examples.PaxosMachine > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { echo "FAIL: exit $code, want 0"; cat "$d/cli.txt" "$d/cli.err"; exit 1; }
diff "$d/lean.txt" "$d/cli.txt" || { echo "FAIL: CLI output differs from Lean's"; exit 1; }
cat "$d/cli.txt"
