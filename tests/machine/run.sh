#!/usr/bin/env bash
# Machines (`leanto check` on @[leanto_machine] machines, Leanto/Machine.lean):
#   bash tests/machine/run.sh [<scratch>]      (from tests/lanes/machines.sh, in /work)
# The correct counter exits 0 and prints OK; the buggy one exits 1 (checked
# directly, never through a pipe) and prints FAIL with the shortest
# counterexample. Every expected line (states, transitions, trace) is what
# Lean itself prints for the same check (tests/machine/Answers.lean);
# nothing is typed by hand here. It also checks that `leanto check` runs
# both parts over the same arguments: machines, then the Spec↔Proof
# check — a good machine must not silence a broken spec, and a machine
# with no specs in its modules is not a spec failure.
set -euo pipefail
base="${1:-$(mktemp -d -t leanto-machine.XXXXXX)}"
. tests/lanes/lib.sh
d="$base/machine"; rm -rf "$d"; mkdir -p "$d"
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

dev_build tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineBuggy tests.fixtures.machine.MachineSorry Specs.FeatureFlags Proofs.FeatureFlags

# Lean's own answers: Machine.check for both fixtures, printed by #eval.
(cd dev && lake env lean ../tests/machine/Answers.lean) > "$d/lean.txt" 2> "$d/lean.err" || {
  bad "Lean evaluation of the fixtures failed"; cat "$d/lean.err"; exit 1; }
section() { # section <marker> <file>: lines after the marker, up to the next
  awk -v m="$1" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$2"
}
want_counter="$(section '== counter ==' "$d/lean.txt")"
want_buggy="$(section '== buggy ==' "$d/lean.txt")"
[ -n "$want_counter" ] && [ -n "$want_buggy" ] || { bad "Lean printed no answers"; cat "$d/lean.txt"; exit 1; }

# The correct machine: exit 0, and stdout is Lean's OK text exactly.
if leanto --root .. check tests.fixtures.machine.MachineCounter > "$d/counter.txt" 2> "$d/counter.err"; then code=0; else code=$?; fi
if [ "$code" -ne 0 ]; then bad "MachineCounter: exit $code, want 0"; cat "$d/counter.txt" "$d/counter.err"
elif [ "$(cat "$d/counter.txt")" != "$want_counter" ]; then
  bad "MachineCounter: CLI output differs from Lean's"; diff <(printf '%s\n' "$want_counter") "$d/counter.txt" || true
else ok "MachineCounter: exit 0, output is Lean's OK text"; fi

# The buggy machine: exit 1, and stdout is Lean's FAIL text, shortest
# counterexample included, exactly.
if leanto --root .. check tests.fixtures.machine.MachineBuggy > "$d/buggy.txt" 2> "$d/buggy.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "MachineBuggy: exit $code, want 1"; cat "$d/buggy.txt" "$d/buggy.err"
elif [ "$(cat "$d/buggy.txt")" != "$want_buggy" ]; then
  bad "MachineBuggy: CLI output differs from Lean's"; diff <(printf '%s\n' "$want_buggy") "$d/buggy.txt" || true
else ok "MachineBuggy: exit 1, output is Lean's FAIL text with the shortest counterexample"; fi

# Both parts, good machine + proved specs: exit 0, machine OK and the
# spec report both printed (the machine module's own native_decide
# theorems are not bad spec theorems).
if leanto --root .. check tests.fixtures.machine.MachineCounter Specs.FeatureFlags Proofs.FeatureFlags > "$d/mixed-ok.txt" 2> "$d/mixed-ok.err"; then code=0; else code=$?; fi
if [ "$code" -ne 0 ]; then bad "mixed good: exit $code, want 0"; cat "$d/mixed-ok.txt" "$d/mixed-ok.err"
elif ! grep -F -x -q "$want_counter" "$d/mixed-ok.txt"; then bad "mixed good: machine OK missing"; cat "$d/mixed-ok.txt"
elif ! grep -F -q "Examples.FeatureFlags.Spec.bucketBelow100: proved" "$d/mixed-ok.txt"; then bad "mixed good: spec report missing"; cat "$d/mixed-ok.txt"
else ok "mixed good machine + proved specs: exit 0, both parts ran"; fi

# Both parts, good machine + broken specs (the proof module is not named,
# so the specs are missing): exit 1 — the machine's presence must never
# silently skip the spec check. The machine OK is still printed.
if leanto --root .. check tests.fixtures.machine.MachineCounter Specs.FeatureFlags > "$d/mixed-bad-spec.txt" 2> "$d/mixed-bad-spec.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "mixed broken spec: exit $code, want 1"; cat "$d/mixed-bad-spec.txt" "$d/mixed-bad-spec.err"
elif ! grep -F -x -q "$want_counter" "$d/mixed-bad-spec.txt"; then bad "mixed broken spec: machine OK missing"; cat "$d/mixed-bad-spec.txt"
elif ! grep -F -q "FAIL Examples.FeatureFlags.Spec.bucketBelow100: missing" "$d/mixed-bad-spec.txt"; then bad "mixed broken spec: spec failure missing"; cat "$d/mixed-bad-spec.txt"
else ok "mixed good machine + broken specs: exit 1, both parts ran"; fi

# Both parts, buggy machine + proved specs: exit 1, the machine's FAIL
# text is Lean's (its first lines) and the specs are still reported proved.
if leanto --root .. check tests.fixtures.machine.MachineBuggy Specs.FeatureFlags Proofs.FeatureFlags > "$d/mixed-bad-machine.txt" 2> "$d/mixed-bad-machine.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "mixed buggy machine: exit $code, want 1"; cat "$d/mixed-bad-machine.txt" "$d/mixed-bad-machine.err"
elif [ "$(head -n "$(printf '%s\n' "$want_buggy" | wc -l)" "$d/mixed-bad-machine.txt")" != "$want_buggy" ]; then bad "mixed buggy machine: FAIL text differs from Lean's"; cat "$d/mixed-bad-machine.txt"
elif ! grep -F -q "Examples.FeatureFlags.Spec.bucketBelow100: proved" "$d/mixed-bad-machine.txt"; then bad "mixed buggy machine: spec report missing"; cat "$d/mixed-bad-machine.txt"
else ok "mixed buggy machine + proved specs: exit 1, both parts ran"; fi

# Narrow exemption, machines only: tests.fixtures.machine.MachineSorry's machine is
# good, but its sorryProof theorem uses sorryAx - not an axiom
# native_decide introduces - so exit 1, with the bad theorem printed.
if leanto --root .. check tests.fixtures.machine.MachineSorry > "$d/sorry.txt" 2> "$d/sorry.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "sorry machine-only: exit $code, want 1"; cat "$d/sorry.txt" "$d/sorry.err"
elif ! grep -F -q "Fixtures.MachineSorry.machine: OK" "$d/sorry.txt"; then bad "sorry machine-only: machine OK missing"; cat "$d/sorry.txt"
elif ! grep -F -q "Fixtures.MachineSorry.sorryProof: depends on sorryAx" "$d/sorry.txt"; then bad "sorry machine-only: sorry theorem not reported"; cat "$d/sorry.txt"
else ok "sorry theorem in a machine module (no specs): exit 1, reported"; fi

# Narrow exemption, specs present: the same sorry theorem still fails
# the check alongside proved specs.
if leanto --root .. check tests.fixtures.machine.MachineSorry Specs.FeatureFlags Proofs.FeatureFlags > "$d/sorry-mixed.txt" 2> "$d/sorry-mixed.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "sorry mixed: exit $code, want 1"; cat "$d/sorry-mixed.txt" "$d/sorry-mixed.err"
elif ! grep -F -q "Examples.FeatureFlags.Spec.bucketBelow100: proved" "$d/sorry-mixed.txt"; then bad "sorry mixed: spec report missing"; cat "$d/sorry-mixed.txt"
elif ! grep -F -q "Fixtures.MachineSorry.sorryProof: depends on sorryAx" "$d/sorry-mixed.txt"; then bad "sorry mixed: sorry theorem not reported"; cat "$d/sorry-mixed.txt"
else ok "sorry theorem in a machine module (+ proved specs): exit 1, reported"; fi

[ $fail = 0 ] || exit 1
echo "machine: both fixtures agree with Lean, exit codes 0 and 1; mixed machine+spec checks run both parts"
