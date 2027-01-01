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
dev_build Examples.PaxosSymmetric paxos-sym-answers
(cd dev && ./.lake/build/bin/paxos-sym-answers) > "$d/lean.txt"
if leanto --root .. check Examples.PaxosSymmetric > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "exit $code, want 0 (the mutant fails agreement as expected)"; cat "$d/cli.txt" "$d/cli.err"; }

# Does file $1 appear, line for line, in file $2? (Whole-line grep counts
# no longer work: a failure's readable steps follow its JSON line, with a
# blank line and steps other machines also print.)
contains_block() {
  awk '
    NR == FNR { pat[++n] = $0; next }
    {
      if ($0 == pat[i + 1]) i++; else if ($0 == pat[1]) i = 1; else i = 0
      if (i == n) { found = 1; exit }
    }
    END { exit(found ? 0 : 1) }' "$1" "$2"
}
for k in sym mutant; do
  want="$(awk -v m="== $k ==" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$d/lean.txt")"
  [ -n "$want" ] || { bad "Lean printed no answer for $k"; continue; }
  # (of a mutant that fails as it should, the CLI says so where Lean's text has FAIL)
  printf '%s\n' "$want" | sed -E 's/(paxosTwoProposersOwnValue): FAIL /\1: failed, as expected: /' > "$d/$k.want"
  if contains_block "$d/$k.want" "$d/cli.txt"
  then echo "ok: $k: CLI output is Lean's"; else bad "$k: CLI output differs from Lean's"; fi
done
grep -q 'paxosSym31: OK' "$d/cli.txt" || bad "paxosSym31 did not pass"
grep -q 'paxosTwoProposersOwnValue: failed, as expected: invariant "agreement"' "$d/cli.txt" || bad "the mutant did not fail agreement"
grep -q 'paxosTwoProposersOwnValue: mutant of Examples.PaxosSymmetric.paxosTwoProposers: fails as expected' "$d/cli.txt" || bad "mutant verdict missing"
# README.md shows the end of the mutant's run: the inputs, without the states
sed -n 's/^  Input "\([^"]*\)".*/\1/p' "$d/mutant.want" > "$d/run"
[ "$(wc -l < "$d/run")" -eq 18 ] || bad "the mutant's run isn't 18 steps, as README.md says"
{ echo '```text'; tail -n 9 "$d/run"; echo '```'; } > "$d/readme.want"
contains_block "$d/readme.want" README.md || { bad "README.md doesn't show the mutant's run as Lean gives it:"; cat "$d/readme.want"; }
read -r sym plain < <(sed -n 's/^sym=\([0-9]*\) plain=\([0-9]*\) .*$/\1 \2/p' "$d/lean.txt")
[ -n "${sym:-}" ] && [ "$sym" -lt "$plain" ] || bad "reduced ${sym:-?} states, not fewer than plain ${plain:-?}"
grep -q ' symOk=true plainOk=true mutantOk=false$' "$d/lean.txt" || bad "verdicts: reduced and plain differ, or the mutant passed"
[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "paxos symmetry: $sym states reduced against $plain; two-proposer mutant fails agreement as expected"
