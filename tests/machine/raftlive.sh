#!/usr/bin/env bash
# Raft leader-election liveness (`leanto check`, Examples/RaftMachineLive.lean):
#   bash tests/machine/raftlive.sh
# Two sibling machines on the Raft election model (3 nodes, 2 timeouts),
# under weak fairness of delivering each packet in flight:
#   raftLeaderEventually    `◇leader` — holds in this bounded model (the
#                           bound excludes the three-way split vote that
#                           defeats election in unbounded Raft; see the
#                           module doc).
#   raftLeaderUncontested   `□(uncontested → ◇leader)` — holds, and its
#                           trigger is reachable (Lean counts the states).
# Stdout and exit code are exactly what Lean itself reports for the same
# checks (tests/machine/RaftLiveAnswers.lean: the text, and ok/inconclusive
# from which the code is derived, failure outranking inconclusive as in
# `leanto check`). Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-raftlive.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

(cd dev && lake build -q Examples.RaftMachineLive)
(cd dev && lake env lean ../tests/machine/RaftLiveAnswers.lean) > "$d/lean.txt"

section() { # section marker file: lines after the marker, up to the next marker or verdict line
  awk -v m="$1" 'found && /^== .* ==$/ {exit} found && /^(eventually|uncontested) ok=/ {exit} found {print} $0 == m {found=1}' "$2"
}

{ section '== eventually ==' "$d/lean.txt"; section '== uncontested ==' "$d/lean.txt"; } > "$d/want.txt"
[ -s "$d/want.txt" ] || { bad "Lean printed no answers"; cat "$d/lean.txt"; exit 1; }
if grep -Eq '^(eventually|uncontested) ok=false inconclusive=false' "$d/lean.txt"; then wantcode=1
elif grep -Eq '^(eventually|uncontested) ok=.* inconclusive=true' "$d/lean.txt"; then wantcode=3
else wantcode=0; fi

if leanto --root .. check Examples.RaftMachineLive > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
if [ "$code" -ne "$wantcode" ]; then
  bad "exit $code, want $wantcode (from Lean's verdicts)"; cat "$d/cli.txt" "$d/cli.err"
elif ! diff -q "$d/want.txt" "$d/cli.txt" > /dev/null; then
  bad "CLI output differs from Lean's"; diff "$d/want.txt" "$d/cli.txt" || true
else
  ok "exit $wantcode, output is Lean's"
fi

grep -q 'liveness "leaderEventually" (eventually) holds' "$d/cli.txt" \
  || bad "leaderEventually: holds line missing"
grep -q 'liveness "leaderAfterUncontestedTimeout" (leads-to) holds' "$d/cli.txt" \
  || bad "leaderAfterUncontestedTimeout: holds line missing"
n="$(awk '$1 == "uncontestedReachableCount" {print $2}' "$d/lean.txt")"
[ -n "$n" ] && [ "$n" != "0" ] \
  || bad "uncontested trigger unreachable in the bounded model (count '$n'), so the leads-to would be vacuous"

[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "raft liveness: ◇leader and □(uncontested → ◇leader) hold in the bounded model under weak fairness of delivering each packet (trigger reachable in $n states), both as Lean prints them"
