#!/usr/bin/env bash
# Liveness at the bound (`leanto check`, Leanto/Machine.lean):
#   bash tests/machine/bound.sh
# tests.fixtures.machine.MachineClamped fails `reachesFive` only because of its clamp
# self-loop at the bound, so it is INCONCLUSIVE (bound) with exit 3;
# tests.fixtures.machine.MachineClampedBug also stalls below the bound, so it FAILs
# with exit 1. Each machine's stdout and exit code are exactly what Lean
# itself reports for the same check (tests/machine/BoundAnswers.lean:
# the text, and ok/inconclusive from which the code is derived).
# Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-bound.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

dev_build tests.fixtures.machine.MachineClamped tests.fixtures.machine.MachineClampedBug
(cd dev && lake env lean ../tests/machine/BoundAnswers.lean) > "$d/lean.txt"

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

run_case clamped tests.fixtures.machine.MachineClamped '== clamped ==' clamped
run_case bug tests.fixtures.machine.MachineClampedBug '== bug ==' bug

grep -q 'INCONCLUSIVE (bound)' "$d/clamped.txt" || bad "clamped: no INCONCLUSIVE (bound) printed"
grep -q 'FAIL liveness "reachesFive"' "$d/bug.txt" || bad "bug: no liveness FAIL printed"
if grep -q 'FAIL liveness' "$d/clamped.txt"; then bad "clamped: reported as a bug, not inconclusive"; fi
if grep -q ': OK:' "$d/clamped.txt"; then bad "clamped: reported as a pass"; fi

[ $fail = 0 ] || { cat "$d/clamped.txt" "$d/bug.txt"; exit 1; }
echo "liveness at the bound: clamped counter is INCONCLUSIVE (bound) exit 3, stall below the bound FAILs exit 1, both as Lean prints them"
