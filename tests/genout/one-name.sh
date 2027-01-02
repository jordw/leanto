#!/bin/bash
# Two exported functions of one name in a model: gen says which of them has it, and what the other is called.
#   bash tests/genout/one-name.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/one-name"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.same.Second
dev_build $M
for i in 1 2; do # (the second time from the cache)
  LEANTO_GEN_CACHE=1 LEANTO_GEN_CACHE_DIR="$d/cache" leanto gen $M --to ts --out "$d/ts" > "$d/log" 2>&1 || { echo "FAIL: gen"; cat "$d/log"; exit 1; }
  grep -q 'note: `Machine.Second.report` is `report2` in the generated code, as `Machine.First.report` is `report` there' "$d/log" || { echo "FAIL: it doesn't say so ($i)"; cat "$d/log"; exit 1; }
done
echo "genout one-name: passed"
