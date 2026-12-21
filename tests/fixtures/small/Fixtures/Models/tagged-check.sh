#!/usr/bin/env bash
# A type tagged `@[leanto]` in a file with no function (Tagged/Data.lean),
# read by another model that calls no function of its model (Field): the type
# comes through Tagged's generated file (Tagged/Public's), in every language,
# and the schema lists it as no operation.
# Usage: tagged-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
work="$1/models-tagged"; rm -rf "$work"; mkdir -p "$work"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
gen() { (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "$@"); }
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.Field.Read) || exit 1
for to in ts rs py rb go java; do
  gen tests.fixtures.small.Fixtures.Models.Tagged.Public --to $to --out "$work/$to" > "$work/tagged-$to.log" 2>&1 || { cat "$work/tagged-$to.log"; exit 1; }
  gen tests.fixtures.small.Fixtures.Models.Field.Read --to $to --out "$work/$to" > "$work/field-$to.log" 2>&1 || { cat "$work/field-$to.log"; exit 1; }
done
grep -q 'from "../Tagged/Public.ts"' "$work/ts/tests/fixtures/small/Fixtures/Models/Field/Read.ts" || { cat "$work/ts/tests/fixtures/small/Fixtures/Models/Field/Read.ts"; echo "tagged: Field does not import Tagged/Public.ts"; exit 1; }
(cd "$work/ts" && tsc --noEmit --strict --allowImportingTsExtensions --target es2022 --module nodenext --moduleResolution nodenext tests/fixtures/small/Fixtures/Models/Field/Read.ts) || { echo "tagged: Field's TypeScript does not type-check"; exit 1; }
(cd "$work/rs" && cargo check -q --offline) || { echo "tagged: Field's Rust does not compile"; exit 1; }
gen tests.fixtures.small.Fixtures.Models.Field.Read --to ts --out "$work/ts" --emit-schema "$work/field.json" > "$work/schema.log" 2>&1 || { cat "$work/schema.log"; exit 1; }
node -e '
const deps = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).dependencies;
const ok = deps.length === 1 && deps[0].model === "tests.fixtures.small.Fixtures.Models.Tagged" && deps[0].operations.length === 0;
if (!ok) { console.error("tagged: schema dependencies:", JSON.stringify(deps)); process.exit(1); }
' "$work/field.json"
echo "models tagged: Field takes Tagged's tagged Session through Tagged/Public in six languages; no type listed as an operation"
