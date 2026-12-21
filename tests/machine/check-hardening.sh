#!/usr/bin/env bash
# `leanto check` hardening (Leanto/Cli/Main.lean), tests.fixtures.machine.CheckHardening and
# tests.fixtures.machine.CheckHardeningEmpty (files of their own):
#   bash tests/machine/check-hardening.sh
# 1. The `native_decide` exemption is narrowed to machine-certificate
#    theorems and liftings built only from them: the fixture's
#    `counter_certified` and `counter_invariants` are not reported, its
#    unrelated `native_decide` theorem is, and its `Spec.allInv` (proved
#    through the certificate) is reported as proved by `native_decide`
#    (compiler-trusted) and fails — the existing rule for specs.
# 2. A named module with no machine and no specs prints a note on
#    stderr naming it, and the exit code is unchanged (0).
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-check-hardening.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

dev_build tests.fixtures.machine.CheckHardening tests.fixtures.machine.CheckHardeningEmpty

if leanto --root .. check tests.fixtures.machine.CheckHardening > "$d/out.txt" 2> "$d/err.txt"; then code=0; else code=$?; fi
if [ "$code" -ne 1 ]; then bad "CheckHardening: exit $code, want 1"; cat "$d/out.txt" "$d/err.txt"
elif ! grep -F -q "Fixtures.CheckHardening.counter: OK" "$d/out.txt"; then
  bad "CheckHardening: machine OK missing"; cat "$d/out.txt"
elif ! grep -F -q "FAIL Fixtures.CheckHardening.Spec.allInv: proved by native_decide (compiler-trusted)" "$d/out.txt"; then
  bad "CheckHardening: spec not reported as proved by native_decide"; cat "$d/out.txt"
elif ! grep -F -q "Fixtures.CheckHardening.unrelated_native: depends on non-standard axioms" "$d/out.txt"; then
  bad "CheckHardening: unrelated native_decide theorem not reported"; cat "$d/out.txt"
elif grep -F -q "counter_certified: depends" "$d/out.txt"; then
  bad "CheckHardening: certificate theorem reported"; cat "$d/out.txt"
elif grep -F -q "counter_invariants: depends" "$d/out.txt"; then
  bad "CheckHardening: lifting theorem reported"; cat "$d/out.txt"
elif grep -F -q "nothing checked" "$d/err.txt"; then
  bad "CheckHardening: spurious nothing-checked note"; cat "$d/err.txt"
else ok "certificate + lifting exempt; unrelated native_decide and native_decide spec reported (exit 1)"; fi

if leanto --root .. check tests.fixtures.machine.CheckHardeningEmpty > "$d/empty.txt" 2> "$d/empty.err"; then code=0; else code=$?; fi
if [ "$code" -ne 0 ]; then bad "CheckHardeningEmpty: exit $code, want 0"; cat "$d/empty.txt" "$d/empty.err"
elif ! grep -F -q "tests.fixtures.machine.CheckHardeningEmpty: no @[leanto_machine] and no specs in this module (nothing checked)" "$d/empty.err"; then
  bad "CheckHardeningEmpty: no note on stderr naming the module"; cat "$d/empty.txt" "$d/empty.err"
else ok "empty module: note on stderr, exit 0"; fi

[ $fail = 0 ] || exit 1
echo "check hardening: native_decide exemption narrowed to certificates and their liftings; empty modules noted"
