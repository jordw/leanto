#!/usr/bin/env bash
# A chain of models: G uses A, A uses B. G's output imports A's file, which
# imports B's, and G's proof covers B's code; so gen of G checks every file
# in the chain against what this leanto generates, B's included, and refuses
# when one is stale.
# Usage: chain-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
work="$1/models-chain"; rm -rf "$work"; mkdir -p "$work"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
gen() { (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "$@"); }
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.G.Api) || exit 1
for m in B A G; do gen "tests.fixtures.small.Fixtures.Models.$m.Api" --to ts --out "$work/ok" > "$work/$m.log" 2>&1 || { cat "$work/$m.log"; exit 1; }; done
cp -r "$work/ok" "$work/stale"
echo "export const stale = 1;" >> "$work/stale/tests/fixtures/small/Fixtures/Models/B/Api.ts"
if gen tests.fixtures.small.Fixtures.Models.G.Api --to ts --out "$work/stale" > "$work/stale.log" 2>&1; then
  echo "models chain: gen of G accepted a stale B file two models down"; exit 1
fi
grep -q "differs from what this leanto generates for tests.fixtures.small.Fixtures.Models.B.Api" "$work/stale.log" || { cat "$work/stale.log"; exit 1; }
echo "models chain: G's gen checks B's file through A"
