#!/bin/bash
# Constants (exports with no arguments) are exempt from --require-spec:
# their value is in the schema. tests.fixtures.machine.ConstantExport has a constant and
# a function with one proved spec: --require-spec=all passes. A function
# with no spec still fails, naming it and where to add the spec.
#   bash tests/genout/constant.sh   (from tests/lanes/checks.sh, in /work)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d)"; trap 'rm -rf "$d"' EXIT
dev_build tests.fixtures.machine.ConstantExport tests.fixtures.machine.ContractPositionsLib
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }
if leanto gen tests.fixtures.machine.ConstantExport --to ts --out "$d/out" --proofs tests.fixtures.machine.ConstantExport --require-spec=all --emit-schema "$d/schema.json" > "$d/log" 2>&1 \
  && grep -rq "answer" "$d/out" && grep -q '"lean": "Fixtures.ConstantExport.answer"' "$d/schema.json"; then
  ok "constant exempt from --require-spec=all (function's proved spec suffices)"
else bad "constant: --require-spec=all refused a constant export"; cat "$d/log"; fi
# a function with no spec still refused, naming it and the fix
if leanto gen tests.fixtures.machine.ConstantExport --to ts --out "$d/out2" --proofs tests.fixtures.machine.ContractPositionsLib --require-spec=all > "$d/log2" 2>&1; then
  bad "no-spec function passed --require-spec=all"
elif grep -q "doubled" "$d/log2" && grep -q "add a spec in the modules of --proofs (tests.fixtures.machine.ContractPositionsLib)" "$d/log2"; then
  ok "a function without a spec is refused by name, with the fix"
else bad "no-spec refusal does not name the function or the fix"; cat "$d/log2"; fi
[ $fail -eq 0 ] && echo "genout constant: passed" || { echo "genout constant: FAILED"; exit 1; }
