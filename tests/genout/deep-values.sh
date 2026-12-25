#!/bin/bash
# What checks an argument in TypeScript goes round a loop where a type has fields of its own type: a value a million levels deep is let
# through, and one that is wrong at the bottom is refused.
#   bash tests/genout/deep-values.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/deep-values"; rm -rf "$d"; mkdir -p "$d"
F=tests.fixtures.small.Fixtures.RecursiveTypes; R=tests.fixtures.machine.Refuses
dev_build $F $R
for m in $F $R; do leanto gen $m --to ts --out "$d/ts" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }; done
cp tests/genout/deep-values.mts "$d/"; echo '{"type":"module"}' > "$d/package.json"
node "$d/deep-values.mts"
echo "genout deep values: passed"
