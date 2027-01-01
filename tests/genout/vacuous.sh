#!/bin/bash
# What gen --require-spec=all says to do: a spec that is proved and says nothing has to say more, in Spec.lean;
# only one that isn't proved is to be proved, in Proof.lean.
#   bash tests/genout/vacuous.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/vacuous"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
M=tests.fixtures.machine.RefusedVacuous
dev_build $M
if leanto gen $M --to ts --out "$d/out" --proofs $M --require-spec=all > "$d/log" 2>&1; then fail "a vacuous spec counted"; fi
grep -q "Spec.twiceIsTwice: proved, but says nothing: strengthen or replace it in the modules of --proofs (tests.fixtures.machine.RefusedVacuous)" "$d/log" || fail "it doesn't say to change the vacuous spec"
if grep -q "prove .*twiceIsTwice" "$d/log"; then fail "it says to prove what is proved"; fi
grep -q "prove .*Spec.thriceAtLeast in the modules of --proofs (tests.fixtures.machine.RefusedVacuous)" "$d/log" || fail "it doesn't say to prove the spec without a proof"
echo "genout vacuous: passed"
