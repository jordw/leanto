#!/usr/bin/env bash
# Paxos under symmetry reduction and with two proposers
# (Examples/PaxosSymmetric.lean):
#   bash tests/machine/paxos-sym.sh
# paxosSym31 (3 nodes, 1 proposer, the acceptors interchangeable) passes with
# fewer states than the same machine without `canon`; paxosTwoProposersOwnValue
# (2 proposers, the proposer ignoring the highest accepted value) is a
# @[leanto_mutant] of the good two-proposer machine that fails
# `agreement` with a trace, so the run passes (exit 0). The CLI's stdout is exactly what Lean prints for the
# same checks (tests/machine/PaxosSymAnswers.lean); counts come from Lean's own line.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-paxsym.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
dev_build Examples.PaxosSymmetric
(cd dev && lake env lean ../tests/machine/PaxosSymAnswers.lean) > "$d/lean.txt"
if leanto --root .. check Examples.PaxosSymmetric > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "exit $code, want 0 (the mutant fails agreement as expected)"; cat "$d/cli.txt" "$d/cli.err"; }
for k in sym mutant; do
  want="$(awk -v m="== $k ==" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$d/lean.txt")"
  [ -n "$want" ] || { bad "Lean printed no answer for $k"; continue; }
  if [ "$(printf '%s\n' "$want" | grep -c .)" = "$(grep -F -x -c -f <(printf '%s\n' "$want") "$d/cli.txt")" ]
  then echo "ok: $k: CLI output is Lean's"; else bad "$k: CLI output differs from Lean's"; fi
done
grep -q 'paxosSym31: OK' "$d/cli.txt" || bad "paxosSym31 did not pass"
grep -q 'paxosTwoProposersOwnValue: FAIL invariant "agreement"' "$d/cli.txt" || bad "the mutant did not fail agreement"
grep -q 'paxosTwoProposersOwnValue: mutant of Examples.PaxosSymmetric.paxosTwoProposers: FAILS as expected' "$d/cli.txt" || bad "mutant verdict missing"
read -r sym plain < <(sed -n 's/^sym=\([0-9]*\) plain=\([0-9]*\) .*$/\1 \2/p' "$d/lean.txt")
[ -n "${sym:-}" ] && [ "$sym" -lt "$plain" ] || bad "reduced ${sym:-?} states, not fewer than plain ${plain:-?}"
grep -q ' symOk=true plainOk=true mutantOk=false$' "$d/lean.txt" || bad "verdicts: reduced and plain differ, or the mutant passed"
[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "paxos symmetry: $sym states reduced against $plain; two-proposer mutant fails agreement as expected"
