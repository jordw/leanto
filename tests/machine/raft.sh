#!/usr/bin/env bash
# Raft election machine (Examples/RaftMachine.lean) under `leanto check`:
#   bash tests/machine/raft.sh
# Exit 0, and stdout is exactly what Lean itself prints for the same check
# (tests/machine/RaftAnswers.lean): states, transitions and the verdict are
# never typed here. A failing invariant would exit 1 with its trace.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-raft.XXXXXX)"; trap 'rm -rf "$d"' EXIT
(cd dev && lake build -q Examples.RaftMachine)
(cd dev && lake env lean ../tests/machine/RaftAnswers.lean) > "$d/lean.txt"
if leanto --root .. check Examples.RaftMachine > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { echo "FAIL: exit $code, want 0"; cat "$d/cli.txt" "$d/cli.err"; exit 1; }
diff "$d/lean.txt" "$d/cli.txt" || { echo "FAIL: CLI output differs from Lean's"; exit 1; }
cat "$d/cli.txt"
