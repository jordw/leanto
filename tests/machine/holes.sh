#!/usr/bin/env bash
# Two soundness holes in `leanto check` (Leanto/Cli/Main.lean), closed:
#   bash tests/machine/holes.sh [<scratch>]      (from tests/lanes/checks.sh, in /work)
# 1. machines are selected by the module that declares them, not by
#    declaration-name prefix: one under another namespace is still run
#    (a good one prints Lean's OK text, a buggy one exits 1 with Lean's FAIL text);
# 2. only axioms `native_decide` itself generated are exempt: hand-written
#    axioms named like them (wrong shape; right shape but false) are
#    reported, while the real native_decide theorems of
#    tests.fixtures.machine.MachineCounter and Examples.RaftMachine are still accepted.
set -euo pipefail
base="${1:-$(mktemp -d -t leanto-holes.XXXXXX)}"
. tests/lanes/lib.sh
d="$base/holes"; rm -rf "$d"; mkdir -p "$d"
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

(cd dev && lake build -q tests.fixtures.machine.MachineNsGood tests.fixtures.machine.MachineNsBad tests.fixtures.machine.MachineFakeAxiom tests.fixtures.machine.MachineCounter Examples.RaftMachine)

(cd dev && lake env lean ../tests/machine/HolesAnswers.lean) > "$d/lean.txt" 2> "$d/lean.err" || {
  bad "Lean evaluation of the fixtures failed"; cat "$d/lean.err"; exit 1; }
section() {
  awk -v m="$1" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$2"
}
want_good="$(section '== nsgood ==' "$d/lean.txt")"
want_bad="$(section '== nsbad ==' "$d/lean.txt")"
[ -n "$want_good" ] && [ -n "$want_bad" ] || { bad "Lean printed no answers"; cat "$d/lean.txt"; exit 1; }

# 1. a machine under a non-prefix namespace is run
if leanto --root .. check tests.fixtures.machine.MachineNsGood > "$d/nsgood.txt" 2> "$d/nsgood.err"; then code=0; else code=$?; fi
if [ "$code" -ne 0 ]; then bad "NsGood: exit $code, want 0"; cat "$d/nsgood.txt" "$d/nsgood.err"
elif [ "$(cat "$d/nsgood.txt")" != "$want_good" ]; then bad "NsGood: output is not Lean's OK text (machine skipped?)"; cat "$d/nsgood.txt"
else ok "NsGood (namespace NsGood in tests.fixtures.machine.MachineNsGood): run, output is Lean's OK text"; fi

if leanto --root .. check tests.fixtures.machine.MachineNsBad > "$d/nsbad.txt" 2> "$d/nsbad.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "NsBad: exit $code, want 1"; cat "$d/nsbad.txt" "$d/nsbad.err"
elif [ "$(cat "$d/nsbad.txt")" != "$want_bad" ]; then bad "NsBad: output is not Lean's FAIL text"; cat "$d/nsbad.txt"
else ok "NsBad (non-prefix namespace, buggy): exit 1, output is Lean's FAIL text"; fi

# 2. hand-written native_decide-named axioms are rejected
if leanto --root .. check tests.fixtures.machine.MachineFakeAxiom > "$d/fake.txt" 2> "$d/fake.err"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "FakeAxiom: exit $code, want 1"; cat "$d/fake.txt" "$d/fake.err"
elif ! grep -F -q "Fixtures.MachineFakeAxiom.bogusFalse: depends on non-standard axioms" "$d/fake.txt"; then bad "FakeAxiom: bogusFalse not reported"; cat "$d/fake.txt"
elif ! grep -F -q "Fixtures.MachineFakeAxiom.bogusShape: depends on non-standard axioms" "$d/fake.txt"; then bad "FakeAxiom: bogusShape not reported"; cat "$d/fake.txt"
else ok "hand-written native_decide-named axioms (wrong shape; false): exit 1, both reported"; fi

# ... while real native_decide theorems are still accepted
for m in tests.fixtures.machine.MachineCounter Examples.RaftMachine; do
  if leanto --root .. check "$m" > "$d/$m.txt" 2> "$d/$m.err"; then code=0; else code=$?; fi
  if [ "$code" -ne 0 ]; then bad "$m: exit $code, want 0"; cat "$d/$m.txt" "$d/$m.err"
  elif grep -F -q "depends on" "$d/$m.txt"; then bad "$m: a native_decide theorem was reported"; cat "$d/$m.txt"
  else ok "$m: real native_decide theorems accepted"; fi
done

[ $fail = 0 ] || exit 1
echo "holes: non-prefix-namespace machines run; forged native_decide axioms rejected, real ones accepted"
