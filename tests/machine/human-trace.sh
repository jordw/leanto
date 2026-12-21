#!/usr/bin/env bash
# Human-readable machine counterexamples (`leanto check`):
#   bash tests/machine/human-trace.sh
# tests.fixtures.machine.MachineHumanTrace's three machines fail three
# ways (invariant, stuck, liveness lasso). Each check's stdout and exit
# code are exactly what Lean itself reports for the same check
# (tests/machine/HumanTraceAnswers.lean: the text; the quota JSON trace
# on its own; and Machine.humanStepsText of a long trace, whose middle
# must be elided). Nothing expected is typed here beyond picking which
# of Lean's lines to look for: the JSON counterexample line and the
# verdict text are unchanged, and the human-readable steps follow them.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-human-trace.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

mod=tests.fixtures.machine.MachineHumanTrace
dev_build "$mod"
(cd dev && lake env lean ../tests/machine/HumanTraceAnswers.lean) > "$d/lean.txt" 2> "$d/lean.err" || {
  bad "Lean evaluation of the fixtures failed"; cat "$d/lean.err"; exit 1; }

section() { # section <marker> <file>
  awk -v m="$1" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$2"
}

for k in quota stuck pingpong; do
  [ -n "$(section "== $k ==" "$d/lean.txt")" ] || { bad "Lean printed no answer for $k"; exit 1; }
done

if leanto --root .. check "$mod" > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 1 ] || { bad "exit $code, want 1"; cat "$d/cli.txt" "$d/cli.err"; }

# Does file $1 appear, line for line, in file $2? (A section can share
# lines with another machine's, so whole-line greps are not enough.)
contains_block() { # file $1 in file $2, line for line (awk sliding match)
  awk '
    NR == FNR { pat[++n] = $0; next }
    {
      if ($0 == pat[i + 1]) i++; else if ($0 == pat[1]) i = 1; else i = 0
      if (i == n) { found = 1; exit }
    }
    END { exit(found ? 0 : 1) }' "$1" "$2"
}

for k in quota stuck pingpong; do
  section "== $k ==" "$d/lean.txt" > "$d/$k.want"
  if contains_block "$d/$k.want" "$d/cli.txt"
  then ok "$k: CLI output is Lean's"; else bad "$k: CLI output differs from Lean's"; fi
done
# The JSON counterexample line is unchanged: it is Lean's traceText.
json="$(section '== quota-json ==' "$d/lean.txt")"
grep -F -x -q "shortest counterexample: $json" "$d/cli.txt" \
  && ok "quota: JSON counterexample line unchanged" \
  || bad "quota: JSON counterexample line changed or missing"

# The verdict lines are unchanged.
grep -F -q 'FAIL invariant "withinQuota"' "$d/cli.txt" || bad "quota: verdict line missing"
grep -F -q 'FAIL no settled state is reachable from a reachable state' "$d/cli.txt" || bad "stuck: verdict line missing"
grep -F -q 'FAIL liveness "reachesThree"' "$d/cli.txt" || bad "pingpong: verdict line missing"

# The human-readable steps follow, marking each failure.
grep -F -q 'Initial state' "$d/cli.txt" || bad "no Initial state line"
grep -F -q 'invariant violated' "$d/cli.txt" || bad "invariant step not marked"
grep -F -q 'stuck (no settled state reachable from here)' "$d/cli.txt" || bad "stuck step not marked"
grep -F -q 'loop starts here' "$d/cli.txt" || bad "lasso loop start not marked"
grep -F -q 'this cycle repeats forever' "$d/cli.txt" || bad "lasso cycle not marked"

# A long trace elides its middle (Lean's humanStepsText of 40 steps).
grep -F -q 'step(s) omitted' "$d/lean.txt" || bad "long trace: no elision printed"
long="$(section '== long ==' "$d/lean.txt")"
[ "$(printf '%s\n' "$long" | grep -c 'Initial state')" -eq 1 ] || bad "long trace: Initial state missing"
[ "$(printf '%s\n' "$long" | grep -c .)" -le 25 ] || bad "long trace: too many lines printed"

[ $fail = 0 ] || { cat "$d/cli.txt"; exit 1; }
echo "human trace: invariant, stuck and lasso failures print Lean's text with readable steps, JSON unchanged"
