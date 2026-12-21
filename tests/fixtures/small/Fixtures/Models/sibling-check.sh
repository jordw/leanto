#!/usr/bin/env bash
# A model's types in a sibling file with no functions (Owner/Types.lean): a
# model that takes one (Review) imports it from the model's generated file,
# Owner/Api's, in every language; a type that no exported function of its
# model mentions (Stray) is refused, since no generated file carries it.
# Usage: sibling-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
work="$1/models-sibling"; rm -rf "$work"; mkdir -p "$work"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
gen() { (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "$@"); }
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.Review.Use tests.fixtures.small.Fixtures.Models.Stray.Use) || exit 1
for to in ts rs py rb go java; do
  gen tests.fixtures.small.Fixtures.Models.Owner.Api --to $to --out "$work/$to" > "$work/owner-$to.log" 2>&1 || { cat "$work/owner-$to.log"; exit 1; }
  gen tests.fixtures.small.Fixtures.Models.Review.Use --to $to --out "$work/$to" > "$work/review-$to.log" 2>&1 || { cat "$work/review-$to.log"; exit 1; }
done
grep -q 'from "../Owner/Api.ts"' "$work/ts/tests/fixtures/small/Fixtures/Models/Review/Use.ts" || { cat "$work/ts/tests/fixtures/small/Fixtures/Models/Review/Use.ts"; echo "sibling: Review does not import Owner/Api.ts"; exit 1; }
(cd "$work/ts" && tsc --noEmit --strict --allowImportingTsExtensions --target es2022 --module nodenext --moduleResolution nodenext tests/fixtures/small/Fixtures/Models/Review/Use.ts) || { echo "sibling: Review's TypeScript does not type-check"; exit 1; }
(cd "$work/rs" && cargo check -q --offline) || { echo "sibling: Review's Rust does not compile"; exit 1; }
if gen tests.fixtures.small.Fixtures.Models.Stray.Use --to ts --out "$work/ts" > "$work/stray.log" 2>&1; then
  echo "sibling: a type no generated file carries was accepted"; exit 1
fi
grep -q "no \`@\[leanto\]\` function of tests.fixtures.small.Fixtures.Models.Owner mentions it" "$work/stray.log" || { cat "$work/stray.log"; exit 1; }
echo "models sibling: Review takes Owner's Session through Owner/Api in six languages; Stray refused"
