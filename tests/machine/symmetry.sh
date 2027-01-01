#!/usr/bin/env bash
# Symmetry reduction (`canon`, Leanto/Machine.lean):
#   bash tests/machine/symmetry.sh
# tests.fixtures.machine.MachineSym has four reduced machines: symGood holds, symBuggy fails
# with a counterexample lifted to a real run, symWrong is not a symmetry
# (the audit fails it), symLive declares liveness (refused); so `leanto check`
# exits 1. Each machine's stdout lines are exactly what Lean prints for the
# same check (tests/machine/SymAnswers.lean), and the reduced machines'
# verdicts and state counts are compared, from Lean's own line, with the same
# machines without `canon`. Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-sym.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
mod=tests.fixtures.machine.MachineSym
dev_build "$mod"
(cd dev && lake env lean ../tests/machine/SymAnswers.lean) > "$d/lean.txt"
if leanto --root .. check "$mod" > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 1 ] || { bad "exit $code, want 1"; cat "$d/cli.txt" "$d/cli.err"; }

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
for k in good buggy wrong live; do
  want="$(awk -v m="== $k ==" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$d/lean.txt")"
  [ -n "$want" ] || { bad "Lean printed no answer for $k"; continue; }
  # (of a mutant that fails as it should, the CLI says so where Lean's text has FAIL)
  printf '%s\n' "$want" | sed -E 's/(symBuggy): FAIL /\1: failed, as expected: /' > "$d/$k.want"
  if contains_block "$d/$k.want" "$d/cli.txt"
  then echo "ok: $k: CLI output is Lean's"; else bad "$k: CLI output differs from Lean's"; fi
done
grep -q 'symGood: OK' "$d/cli.txt" || bad "symGood did not pass"
grep -q 'symBuggy: failed, as expected: invariant "atMostOneCritical"' "$d/cli.txt" || bad "symBuggy did not fail its invariant"
grep -q 'symBuggy: mutant of Fixtures.MachineSym.symGood: fails as expected' "$d/cli.txt" || bad "symBuggy mutant verdict missing"
grep -q 'symWrong: FAIL symmetry audit' "$d/cli.txt" || bad "symWrong was not caught by the audit"
grep -q 'symLive: REFUSED' "$d/cli.txt" || bad "symLive was not refused"
# Exit is 1 for symWrong/symLive above, which would mask a bad-theorem
# report; assert none is printed (the only native_decide left is the
# symGood quotient certificate).
if grep -q "depends on" "$d/cli.txt"; then bad "untrusted theorem reported (depends on ...)"; cat "$d/cli.txt"; fi
# Reduced against plain, from Lean's own line.
read -r red plain < <(sed -n 's/^good reduced=\([0-9]*\) plain=\([0-9]*\) .*$/\1 \2/p' "$d/lean.txt")
[ -n "${red:-}" ] || bad "no counts line from Lean"
[ "$red" -lt "$plain" ] || bad "reduced $red states, not fewer than the plain $plain"
grep -q '^good reduced=.* ok=true plainOk=true$' "$d/lean.txt" || bad "good: reduced and plain verdicts differ"
grep -q '^buggy ok=false plainOk=false$' "$d/lean.txt" || bad "buggy: reduced and plain verdicts differ"
[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "symmetry: reduced $red states against $plain, same verdicts; buggy lifts to a real trace; wrong symmetry caught; liveness refused"
