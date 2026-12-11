#!/bin/bash
# `gen --check` and `contract --check` catch a stale contract block
# (proposals/rpc-interface.md): run from tests/lanes/build.sh after the trees in
# <ct>/gen exist.   bash tests/contract/stale.sh <ct>
set -euo pipefail
ct="${1:?usage: bash tests/contract/stale.sh <ct>}"
. tests/lanes/lib.sh
gen_check() { # <lang> <tree>: gen --check against <tree>; prints leanto's stderr
  leanto --root .. gen Fixtures.Contract --to "$1" --out "$2" --proofs Fixtures.Contract --check 2>&1
}
for l in ts rb py java go rs; do
  gen_check "$l" "$ct/gen/$l" > "$ct/check.out" || { cat "$ct/check.out" >&2; echo "stale: a tree as generated is reported stale ($l)" >&2; exit 1; }
done
# a spec's status changed in a host's committed copy: tested only -> proved
cp -r "$ct/gen/ts" "$ct/stale-ts"
sed -i 's/tested only: Fixtures.Contract.Spec.clampBounded/proved: Fixtures.Contract.Spec.clampBounded/' "$ct/stale-ts/Fixtures/Contract.ts"
if gen_check ts "$ct/stale-ts" > "$ct/check.out"; then echo "stale: a changed block was not reported" >&2; exit 1; fi
grep -q "stale contract block" "$ct/check.out" || { cat "$ct/check.out" >&2; echo "stale: no stale report" >&2; exit 1; }
# a removed block (as before --proofs)
cp -r "$ct/gen/go" "$ct/stale-go"
rm -rf "$ct/stale-go/fixtures"; mkdir -p "$ct/stale-go/fixtures/contract"
if gen_check go "$ct/stale-go" > "$ct/check.out"; then echo "stale: a missing file was not reported" >&2; exit 1; fi
# contract --check: the committed JSON, and a stale one
leanto --root .. contract Fixtures.Contract --proofs Fixtures.Contract --check "$ct/Fixtures.Contract.json" > /dev/null
sed 's/"tested only"/"proved"/' "$ct/Fixtures.Contract.json" > "$ct/stale.json"
if leanto --root .. contract Fixtures.Contract --proofs Fixtures.Contract --check "$ct/stale.json" > "$ct/check.out" 2>&1; then
  echo "stale: a changed contract JSON was not reported" >&2; exit 1; fi
grep -q "changed: Fixtures.Contract.clamp" "$ct/check.out" || { cat "$ct/check.out" >&2; echo "stale: the changed function is not named" >&2; exit 1; }
echo "stale contract blocks are caught"
