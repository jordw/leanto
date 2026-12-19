#!/usr/bin/env bash
# Paxos machine (Examples/PaxosMachine.lean) under `leanto check`:
#   bash tests/machine/paxos.sh
# Exit 0, and stdout is exactly what Lean itself prints for the same check
# (tests/machine/PaxosAnswers.lean): states, transitions and the verdict are
# never typed here. A failing invariant would exit 1 with its trace.
# It also cross-checks the state count against the explorer's complete run
# of the same bounded model (Examples.Explore.Paxos, the cfg bounds in
# Examples/PaxosMachine.lean): both counts come from Lean at run time.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-paxos.XXXXXX)"; trap 'rm -rf "$d"' EXIT
(cd dev && lake build -q Examples.PaxosMachine leanto-explore)
(cd dev && lake env lean ../tests/machine/PaxosAnswers.lean) > "$d/lean.txt"
if leanto --root .. check Examples.PaxosMachine > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { echo "FAIL: exit $code, want 0"; cat "$d/cli.txt" "$d/cli.err"; exit 1; }
diff "$d/lean.txt" "$d/cli.txt" || { echo "FAIL: CLI output differs from Lean's"; exit 1; }
# Cross-check: the explorer explores the same bounded model completely;
# its state count must be the machine's. (Transition counts differ: the
# machine tries every input at every state, the explorer only the enabled
# ones.)
(cd dev && ./.lake/build/bin/leanto-explore paxos --nodes 3 --proposers 1 --timeouts 0 check) > "$d/explore.txt" 2>&1 \
  || { echo "FAIL: explorer check failed"; cat "$d/explore.txt"; exit 1; }
grep -q "all reachable states explored" "$d/explore.txt" \
  || { echo "FAIL: explorer run was not complete"; cat "$d/explore.txt"; exit 1; }
machine_states="$(sed -n 's/.*: OK: \([0-9]*\) states.*/\1/p' "$d/cli.txt")"
explorer_states="$(sed -n 's/^\([0-9]*\) states.*/\1/p' "$d/explore.txt")"
[ -n "$machine_states" ] && [ -n "$explorer_states" ] \
  || { echo "FAIL: could not read a state count"; cat "$d/cli.txt" "$d/explore.txt"; exit 1; }
[ "$machine_states" = "$explorer_states" ] \
  || { echo "FAIL: machine explored $machine_states states, explorer $explorer_states"; exit 1; }
cat "$d/cli.txt"
echo "paxos machine: $machine_states states agree with the explorer's complete run of the same bounded model"
