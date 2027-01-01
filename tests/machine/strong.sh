#!/usr/bin/env bash
# Liveness under strong fairness (`leanto check`, Leanto/Machine.lean):
#   bash tests/machine/strong.sh
# tests.fixtures.machine.MachineStrong holds lockStrong and lockMixed (pass);
# lockWeak, lockStrongF1 and lockStrongF2 are @[leanto_mutant]s of lockStrong that
# fail `eventuallyDone` with lassos, so the run passes (exit 0);
# each machine's stdout lines are exactly what Lean itself prints for the
# same check (tests/machine/StrongAnswers.lean). tests.fixtures.machine.MachineStrongCert
# (built here) proves the passes' certificates. Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-strong.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
mod=tests.fixtures.machine.MachineStrong
dev_build "$mod" tests.fixtures.machine.MachineStrongCert
(cd dev && lake env lean ../tests/machine/StrongAnswers.lean) > "$d/lean.txt"
if leanto --root .. check "$mod" > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "exit $code, want 0 (mutants fail as expected)"; cat "$d/cli.txt" "$d/cli.err"; }
for m in lockWeak lockStrongF1 lockStrongF2; do
  grep -q "$m: mutant of Fixtures.MachineStrong.lockStrong: fails as expected" "$d/cli.txt" || bad "$m: mutant verdict missing"
done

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
for k in weak strong mixed strongf1 strongf2; do
  want="$(awk -v m="== $k ==" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$d/lean.txt")"
  [ -n "$want" ] || { bad "Lean printed no answer for $k"; continue; }
  # (of a mutant that fails as it should, the CLI says so where Lean's text has FAIL)
  printf '%s\n' "$want" | sed -E 's/(lockWeak|lockStrongF1|lockStrongF2): FAIL /\1: failed, as expected: /' > "$d/$k.want"
  if contains_block "$d/$k.want" "$d/cli.txt"
  then echo "ok: $k: CLI output is Lean's"; else bad "$k: CLI output differs from Lean's"; fi
done
grep -q 'lockWeak: failed, as expected: liveness "eventuallyDone"' "$d/cli.txt" || bad "weak: no lasso failure printed"
grep -q 'lockStrongF1: failed, as expected: liveness "eventuallyDone"' "$d/cli.txt" || bad "strongF1: no lasso failure printed"
grep -q 'lockStrongF2: failed, as expected: liveness "eventuallyDone"' "$d/cli.txt" || bad "strongF2: no lasso failure printed"
grep -q 'lockStrong: liveness "eventuallyDone" (eventually) holds under strong fairness' "$d/cli.txt" || bad "strong: pass line missing"
grep -q 'lockMixed: liveness "doneAfterBusy" (leads-to) holds under weak fairness of ta and strong fairness of f1' "$d/cli.txt" || bad "mixed: pass line missing"
[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "strong fairness: weak-fairness mutants fail eventuallyDone as expected with lassos, strong fairness holds with a re-checked certificate, as Lean prints them"
