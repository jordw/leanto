#!/usr/bin/env bash
# Machines (`leanto check` on @[leanto_machine] machines, Leanto/Machine.lean):
#   bash tests/machine/run.sh [<scratch>]      (from tests/lanes/checks.sh, in /work)
# The correct counter exits 0 and prints OK; the buggy one exits 1 (checked
# directly, never through a pipe) and prints FAIL with the shortest
# counterexample. Every expected line (states, transitions, trace) is what
# Lean itself prints for the same check (tests/machine/Answers.lean);
# nothing is typed by hand here.
set -euo pipefail
base="${1:-$(mktemp -d -t leanto-machine.XXXXXX)}"
. tests/lanes/lib.sh
d="$base/machine"; rm -rf "$d"; mkdir -p "$d"
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

(cd dev && lake build -q Fixtures.MachineCounter Fixtures.MachineBuggy)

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
if leanto --root .. check Fixtures.MachineCounter > "$d/counter.txt" 2> "$d/counter.err"; then code=0; else code=$?; fi
if [ "$code" -ne 0 ]; then bad "MachineCounter: exit $code, want 0"; cat "$d/counter.txt" "$d/counter.err"
elif [ "$(cat "$d/counter.txt")" != "$want_counter" ]; then
  bad "MachineCounter: CLI output differs from Lean's"; diff <(printf '%s\n' "$want_counter") "$d/counter.txt" || true
else ok "MachineCounter: exit 0, output is Lean's OK text"; fi

# The buggy machine: exit 1, and stdout is Lean's FAIL text, shortest
# counterexample included, exactly.
if leanto --root .. check Fixtures.MachineBuggy > "$d/buggy.txt" 2> "$d/buggy.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "MachineBuggy: exit $code, want 1"; cat "$d/buggy.txt" "$d/buggy.err"
elif [ "$(cat "$d/buggy.txt")" != "$want_buggy" ]; then
  bad "MachineBuggy: CLI output differs from Lean's"; diff <(printf '%s\n' "$want_buggy") "$d/buggy.txt" || true
else ok "MachineBuggy: exit 1, output is Lean's FAIL text with the shortest counterexample"; fi

[ $fail = 0 ] || exit 1
echo "machine: both fixtures agree with Lean, exit codes 0 and 1"
