#!/bin/bash
# A type of more constructors than a byte has values: Go's compiler takes it.
#   bash tests/genout/many-constructors.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/many-constructors"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.ManyConstructors
dev_build $M
leanto gen $M --to go --out "$d/go" --compile > "$d/log" 2>&1 || { echo "FAIL: gen"; cat "$d/log"; exit 1; }
echo "genout many-constructors: passed"
