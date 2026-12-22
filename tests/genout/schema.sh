#!/bin/bash
# `--emit-schema`: the JSON description of the generated public interface
# (Leanto/Schema/Schema.lean), checked against the generated code:
#   bash tests/genout/schema.sh <scratch>   (from tests/lanes/checks.sh, in /work)
# Pricing (records, an enum, unions, lists, options, Except) is
# generated in all six languages and its schema compared with the committed
# expected file (bin/test --update rewrites it; review that diff by hand).
# Every name in every schema must be defined by the generated code, for
# Names (types named like built-ins), SchemaNames (reserved-word fields and a
# parameter) and HostTwins (a generic type at two instantiations) too. For
# TypeScript and Rust a small caller generated from the schema, referencing
# every function and type name, must compile. A rerun of the Pricing gen
# (a gen-cache hit) must still write the schema, unchanged.
set -euo pipefail
base="${1:?usage: bash tests/genout/schema.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/genout-schema"; rm -rf "$d"; mkdir -p "$d"
(cd /work/dev && lake build -q tests.fixtures.small.Fixtures.Pricing tests.fixtures.small.Fixtures.Names tests.fixtures.small.Fixtures.SchemaNames tests.fixtures.small.Fixtures.HostTwins)
langs="ts py rb go java rs"
to() { for l in $langs; do printf -- '--to %s --out %s/%s ' "$l" "$2" "$l"; done; }
step "gen Pricing in all six languages with --emit-schema"
leanto gen tests.fixtures.small.Fixtures.Pricing $(to x "$d/pricing") --emit-schema "$d/pricing.json" > "$d/pricing.log" 2>&1 ||
  { cat "$d/pricing.log"; exit 1; }
step "gen Names and SchemaNames in all six languages with --emit-schema"
leanto gen tests.fixtures.small.Fixtures.Names $(to x "$d/names") --emit-schema "$d/names.json" > "$d/names.log" 2>&1 ||
  { cat "$d/names.log"; exit 1; }
leanto gen tests.fixtures.small.Fixtures.SchemaNames $(to x "$d/schemanames") --emit-schema "$d/schemanames.json" > "$d/schemanames.log" 2>&1 ||
  { cat "$d/schemanames.log"; exit 1; }
step "the Pricing schema is the committed one (bin/test --update rewrites it)"
expected=/work/tests/genout/schema-expected.json
if $update; then cp "$d/pricing.json" "$expected"; echo "rewrote $expected (--update)"
elif ! diff -u "$expected" "$d/pricing.json"; then
  echo "FAIL: the schema differs (bin/test --update rewrites the expected file)" >&2; exit 1
else echo "ok: the schema matches the committed expected file"; fi
step "gen HostTwins in all six languages with --emit-schema (a generic type at two instantiations)"
leanto gen tests.fixtures.small.Fixtures.HostTwins $(to x "$d/hosttwins") --emit-schema "$d/hosttwins.json" > "$d/hosttwins.log" 2>&1 ||
  { cat "$d/hosttwins.log"; exit 1; }
step "a gen-cache hit still writes the schema, unchanged"
leanto gen tests.fixtures.small.Fixtures.Pricing $(to x "$d/pricing2") --emit-schema "$d/pricing2.json" > "$d/pricing2.log" 2>&1 ||
  { cat "$d/pricing2.log"; exit 1; }
grep -q "proved before" "$d/pricing2.log" ||
  { echo "FAIL: the rerun was not a gen-cache hit (see $d/pricing2.log)"; exit 1; }
diff -q "$d/pricing.json" "$d/pricing2.json" > /dev/null ||
  { echo "FAIL: the schema written on a cache hit differs"; exit 1; }
echo "ok: the cache hit wrote the same schema"
step "every schema name is defined by the generated code; refs resolve; pass conventions hold"
python /work/tests/genout/schema_check.py "$d"
step "a TypeScript caller generated from the schema compiles (every name referenced)"
(cd "$d/pricing/ts" && echo '{"type":"module"}' > package.json &&
  sed 's#"include".*#"include": ["**/*.ts"]#' /work/tests/fixtures/small/config/tsconfig.json > tsconfig.json && tsc -p .)
step "a Rust caller generated from the schema compiles (every name referenced)"
(cd "$d/pricing/rs" && cargo check -q --example schema_caller)
echo "genout-schema: ok"
