#!/usr/bin/env bash
# Paxos, 2 nodes and 2 proposers (Examples/PaxosTwoProposers.lean) under
# `leanto check`:
#   bash tests/machine/paxos-two.sh
# Exit 0, and stdout is exactly what Lean itself prints for the same check
# (tests/machine/PaxosTwoAnswers.lean, compiled): states, transitions and the
# verdict are never typed here. It also cross-checks the state count against
# the model's complete run of the same bounded model, both counts from
# Lean at run time. (The mutant of the same bounds that must fail agreement
# is tests/machine/paxos-sym.sh's.)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-paxtwo.XXXXXX)"; trap 'rm -rf "$d"' EXIT
dev_build Examples.PaxosTwoProposers paxos-two-answers
(cd dev && ./.lake/build/bin/paxos-two-answers) > "$d/lean.txt"
if leanto --root .. check Examples.PaxosTwoProposers > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { echo "FAIL: exit $code, want 0"; cat "$d/cli.txt" "$d/cli.err"; exit 1; }
diff "$d/lean.txt" "$d/cli.txt" || { echo "FAIL: CLI output differs from Lean's"; exit 1; }
grep -q "note:" "$d/cli.err" && { echo "FAIL: the check fell back to the interpreter: $(cat "$d/cli.err")"; exit 1; }
model_states="$(cd dev && ./.lake/build/bin/paxos-two-answers model)"
machine_states="$(sed -n 's/.*: OK: \([0-9]*\) states.*/\1/p' "$d/cli.txt")"
[ -n "$machine_states" ] && [ -n "$model_states" ] \
  || { echo "FAIL: could not read a state count"; cat "$d/cli.txt"; exit 1; }
[ "$machine_states" = "$model_states" ] \
  || { echo "FAIL: machine explored $machine_states states, model $model_states"; exit 1; }
cat "$d/cli.txt"
echo "paxos two proposers: $machine_states states agree with the model's complete run of the same bounded model"
