#!/usr/bin/env bash
# Proved symmetry (`provedSymmetry`, Leanto/Machine.lean and the CLI
# validation in Leanto/Cli/Main.lean):
#   bash tests/machine/symproved.sh
# `symGoodProved` (tests/fixtures/machine/MachineSymProved) names a proved
# `IsSymmetryOn`: the CLI validates it and skips the runtime audit,
# printing `symmetry proved: <theorem>`; the output is exactly what
# Lean prints for the same check (tests/machine/SymProvedAnswers.lean).
# The machines of tests/fixtures/machine/MachineSymProvedBad name a missing theorem,
# another machine's proof, and a non-symmetry declaration: the CLI
# refuses each (exit 1) instead of skipping the audit on trust.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-symproved.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
dev_build tests.fixtures.machine.MachineSymProved tests.fixtures.machine.MachineSymProvedBad
(cd dev && lake env lean ../tests/machine/SymProvedAnswers.lean) > "$d/lean.txt" 2> "$d/lean.err" || {
  bad "SymProvedAnswers failed"; cat "$d/lean.err"; exit 1; }
want="$(awk 'found && /^ok=/ {exit} found {print} /^== proved ==$/ {found=1}' "$d/lean.txt")"
[ -n "$want" ] || { bad "Lean printed no answer"; cat "$d/lean.txt"; exit 1; }
if leanto --root .. check tests.fixtures.machine.MachineSymProved > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "proved machine: exit $code, want 0"; cat "$d/cli.txt" "$d/cli.err"; }
[ "$(cat "$d/cli.txt")" = "$want" ] || { bad "proved machine: CLI output differs from Lean's"; diff <(printf '%s\n' "$want") "$d/cli.txt" || true; }
grep -q 'symmetry proved: Fixtures.MachineSymProved.symGoodProved_symmetry' "$d/cli.txt" || bad "proved machine: OK text does not name the proved symmetry"
grep -q 'symmetry audited' "$d/cli.txt" && bad "proved machine: runtime audit still ran (text says so)"
if leanto --root .. check tests.fixtures.machine.MachineSymProvedBad > "$d/bad.txt" 2> "$d/bad.err"; then code=0; else code=$?; fi
[ "$code" -eq 1 ] || { bad "bogus provedSymmetry machines: exit $code, want 1"; cat "$d/bad.txt" "$d/bad.err"; }
for m in symBogus symWrongProof symWrongType; do
  grep -q "Fixtures.MachineSymProvedBad.$m: REFUSED" "$d/bad.txt" || bad "$m was not refused"; 
done
grep -q ': OK' "$d/bad.txt" && bad "a bogus provedSymmetry machine was reported OK"
[ $fail = 0 ] || { cat "$d/cli.txt" "$d/bad.txt"; exit 1; }
echo "proved symmetry: validated theorem skips the audit (symmetry proved: Fixtures.MachineSymProved.symGoodProved_symmetry); missing, wrong-machine and wrong-type names refused"
