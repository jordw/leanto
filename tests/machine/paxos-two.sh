#!/usr/bin/env bash
# Paxos, 2 nodes and 2 proposers (Examples/PaxosTwoProposers.lean) under
# `leanto check`:
#   bash tests/machine/paxos-two.sh
# Exit 0, and stdout is exactly what Lean itself prints for the same check
# (tests/machine/PaxosTwoAnswers.lean, compiled): states, transitions and the
# verdict are never typed here. It also cross-checks the state count against
# the explorer's complete run of the same bounded model, both counts from
# Lean at run time. (The mutant of the same bounds that must fail agreement
# is tests/machine/paxos-sym.sh's.)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-paxtwo.XXXXXX)"; trap 'rm -rf "$d"' EXIT
(cd dev && lake build -q Examples.PaxosTwoProposers paxos-two-answers leanto-explore)
(cd dev && ./.lake/build/bin/paxos-two-answers) > "$d/lean.txt"
if leanto --root .. check Examples.PaxosTwoProposers > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { echo "FAIL: exit $code, want 0"; cat "$d/cli.txt" "$d/cli.err"; exit 1; }
diff "$d/lean.txt" "$d/cli.txt" || { echo "FAIL: CLI output differs from Lean's"; exit 1; }
grep -q "note:" "$d/cli.err" && { echo "FAIL: the check fell back to the interpreter: $(cat "$d/cli.err")"; exit 1; }
(cd dev && ./.lake/build/bin/leanto-explore paxos --nodes 2 --proposers 2 --timeouts 0 check) > "$d/explore.txt" 2>&1 \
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
echo "paxos two proposers: $machine_states states agree with the explorer's complete run of the same bounded model"
