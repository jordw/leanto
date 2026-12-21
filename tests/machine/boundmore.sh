#!/usr/bin/env bash
# Liveness at the bound, two more cases (`leanto check`, Leanto/Machine.lean):
#   bash tests/machine/boundmore.sh
# tests.fixtures.machine.MachineMixedBound enters a mixed SCC (bound state 3 toggling
# with non-bound 4) at its bound state, so its real lasso FAILs exit 1.
# tests.fixtures.machine.MachineBoundThenBug has an INCONCLUSIVE (bound) first
# property and a really failing second one: both reports print, exit 1.
# Each stdout and exit code are exactly what Lean itself reports
# (tests/machine/BoundMoreAnswers.lean: the text, and ok/inconclusive
# from which the code is derived). Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-boundmore.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

dev_build tests.fixtures.machine.MachineMixedBound tests.fixtures.machine.MachineBoundThenBug
(cd dev && lake env lean ../tests/machine/BoundMoreAnswers.lean) > "$d/lean.txt"

section() { # section marker file: lines after the marker, up to the next marker
  awk -v m="$1" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$2"
}

run_case() { # run_case key module marker verdict-key
  key="$1"; mod="$2"; marker="$3"; vkey="$4"
  want="$(section "$marker" "$d/lean.txt")"
  [ -n "$want" ] || { bad "$key: Lean printed no answer"; return; }
  verdict="$(awk -v m="$vkey" '$1 == m {print; exit}' "$d/lean.txt")"
  [ -n "$verdict" ] || { bad "$key: Lean printed no verdict"; return; }
  if printf '%s\n' "$verdict" | grep -q 'inconclusive=true'; then wantcode=3
  elif printf '%s\n' "$verdict" | grep -q 'ok=true'; then wantcode=0
  else wantcode=1; fi
  if leanto --root .. check "$mod" > "$d/$key.txt" 2> "$d/$key.err"; then code=0; else code=$?; fi
  if [ "$code" -ne "$wantcode" ]; then
    bad "$key: exit $code, want $wantcode (from Lean's verdict: $verdict)"; cat "$d/$key.txt" "$d/$key.err"; return
  fi
  if [ "$(cat "$d/$key.txt")" != "$want" ]; then
    printf '%s\n' "$want" > "$d/$key.want"; diff "$d/$key.want" "$d/$key.txt" || true; return
  fi
  ok "$key: exit $wantcode, output is Lean's"
}

run_case mixed tests.fixtures.machine.MachineMixedBound '== mixed ==' mixed
run_case twoprops tests.fixtures.machine.MachineBoundThenBug '== twoprops ==' twoprops

grep -q 'FAIL liveness "beyondFour"' "$d/mixed.txt" || bad "mixed: no liveness FAIL printed"
grep -q '"back"' "$d/mixed.txt" || bad "mixed: cycle does not visit the non-bound state on back"
if grep -q 'INCONCLUSIVE (bound)' "$d/mixed.txt"; then bad "mixed: reported inconclusive, want a real failure"; fi
grep -q 'INCONCLUSIVE (bound) liveness "returnsFromBound"' "$d/twoprops.txt" || bad "twoprops: first property not reported inconclusive"
grep -q 'FAIL liveness "reachesBound"' "$d/twoprops.txt" || bad "twoprops: second property did not FAIL"
inc_line="$(grep -n 'INCONCLUSIVE (bound)' "$d/twoprops.txt" | head -1 | cut -d: -f1)"
fail_line="$(grep -n 'FAIL liveness' "$d/twoprops.txt" | head -1 | cut -d: -f1)"
[ -n "$inc_line" ] && [ -n "$fail_line" ] && [ "$inc_line" -lt "$fail_line" ] || bad "twoprops: inconclusive report does not precede the failure"
if grep -q ': OK:' "$d/twoprops.txt"; then bad "twoprops: reported as a pass"; fi

[ $fail = 0 ] || { cat "$d/mixed.txt" "$d/twoprops.txt"; exit 1; }
echo "liveness at the bound, more cases: mixed SCC entered at the bound FAILs via its non-bound state, inconclusive-then-failing prints both reports exit 1, both as Lean prints them"
