#!/bin/sh
# Check each `--ts-imports` style with a matching setup (run in the dev
# container from the repo root by bin/test): `run.sh <scratch dir>`.
#   ts   is tests/ts (allowImportingTsExtensions, node --test strips types)
#   bare tsc --noEmit, moduleResolution bundler
#   js   tsc emit with nodenext, then node runs the emitted JavaScript, in an
#        ESM package ("type": "module") and in a CommonJS one
set -eu
tmp="$1"
here="$(dirname "$0")"
for style in bare js; do
  d="$tmp/imports-$style"
  rm -rf "$d"; mkdir -p "$d"
  # Fixtures is built in the dev package (dev/lakefile.toml)
  out="$(cd "$d" && pwd)/gen"
  (cd "$here/../../dev" && lake exe leanto gen Fixtures --to ts --out "$out" --ts-imports "$style" > /dev/null)
  if grep -rq 'from "[^"]*\.ts";' "$d/gen"; then echo "$style: a .ts specifier is left"; exit 1; fi
  spec=""; [ "$style" = js ] && spec=".js"
  sed "s/__SPEC__/$spec/" "$here/main.ts" > "$d/main.ts"
  if [ "$style" = bare ]; then
    cp "$here/bundler.tsconfig.json" "$d/tsconfig.json"
    tsc -p "$d/tsconfig.json"
    echo "bare: tsc --noEmit (bundler) ok"
  else
    cp "$here/node16.tsconfig.json" "$d/tsconfig.json"
    echo '{ "type": "module" }' > "$d/package.json"
    tsc -p "$d/tsconfig.json"
    out="$(node "$d/out/main.js")"
    [ "$out" = "subtotal 752" ] || { echo "js: node printed: $out"; exit 1; }
    echo "js: tsc emit (nodenext) + node ok: $out"
    # a CommonJS package (no "type": "module"): nodenext emits CommonJS,
    # which runs as well; verbatimModuleSyntax would reject it (TS1295)
    echo '{}' > "$d/package.json"; rm -rf "$d/out"
    grep -v verbatimModuleSyntax "$here/node16.tsconfig.json" > "$d/tsconfig.json"
    tsc -p "$d/tsconfig.json"
    out="$(node "$d/out/main.js")"
    [ "$out" = "subtotal 752" ] || { echo "js (CommonJS): node printed: $out"; exit 1; }
    grep -q '"use strict"' "$d/out/main.js" && ! grep -q '^import ' "$d/out/main.js" || { echo "js (CommonJS): not CommonJS output"; exit 1; }
    echo "js: tsc emit (nodenext, CommonJS package) + node ok: $out"
  fi
done
