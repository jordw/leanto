#!/usr/bin/env bash
# A function named as the import of another model's file: JavaScript doesn't load a file with both, so gen refuses.
# Usage: clash-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
work="$1/models-clash"; rm -rf "$work"; mkdir -p "$work"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
gen() { (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "$@"); }
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.Clash.Api) || exit 1
gen tests.fixtures.small.Fixtures.Models.B.Api --to ts --out "$work/ok" > "$work/B.log" 2>&1 || { cat "$work/B.log"; exit 1; }
if gen tests.fixtures.small.Fixtures.Models.Clash.Api --to ts --out "$work/ok" > "$work/clash.log" 2>&1; then
  echo "models clash: gen accepted a function with the name of an import"; exit 1
fi
grep -q "BMod, which is the name of a function and of an import; rename the function" "$work/clash.log" || { cat "$work/clash.log"; exit 1; }
echo "models clash: refused"
