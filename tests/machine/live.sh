#!/usr/bin/env bash
# Liveness under weak fairness (`leanto check`, Leanto/Machine.lean):
#   bash tests/machine/live.sh
# tests.fixtures.machine.MachineMutex holds mutexFair (passes); mutexUnfair and mutexHalfFair are
# @[leanto_mutant]s of it that fail the same property with lassos, so the run passes
# (exit 0) printing each expected failure; each machine's stdout lines are
# exactly what Lean itself prints for the same check
# (tests/machine/LiveAnswers.lean). Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-live.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
mod=tests.fixtures.machine.MachineMutex
dev_build "$mod"
(cd dev && lake env lean ../tests/machine/LiveAnswers.lean) > "$d/lean.txt"
if leanto --root .. check "$mod" > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "exit $code, want 0 (mutants fail as expected)"; cat "$d/cli.txt" "$d/cli.err"; }
grep -q 'mutexUnfair: mutant of Fixtures.MachineMutex.mutexFair: fails as expected' "$d/cli.txt" || bad "mutexUnfair: mutant verdict missing"
grep -q 'mutexHalfFair: mutant of Fixtures.MachineMutex.mutexFair: fails as expected' "$d/cli.txt" || bad "mutexHalfFair: mutant verdict missing"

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
for k in Fair Unfair HalfFair; do
  want="$(awk -v m="== ${k,,} ==" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$d/lean.txt")"
  [ -n "$want" ] || { bad "Lean printed no answer for $k"; continue; }
  # The machine's lines: everything Lean printed for it, in the CLI's output.
  # (of a mutant that fails as it should, the CLI says so where Lean's text has FAIL)
  printf '%s\n' "$want" | sed -E 's/(mutexUnfair|mutexHalfFair): FAIL /\1: failed, as expected: /' > "$d/$k.want"
  if contains_block "$d/$k.want" "$d/cli.txt"
  then echo "ok: mutex$k: CLI output is Lean's"; else bad "mutex$k: CLI output differs from Lean's"; fi
done
grep -q 'failed, as expected: liveness "noStarvation0"' "$d/cli.txt" || bad "unfair: no lasso failure printed"
grep -q 'mutexFair: liveness "noStarvation0"' "$d/cli.txt" || bad "fair: liveness line missing"
[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "liveness: fair mutex holds, unfair/half-fair mutants fail noStarvation0 as expected with lassos, all as Lean prints them"
