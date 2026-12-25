#!/bin/bash
# A type's name that the generated code can't have (in Lean it is in «») is refused in each language with the name and what to do,
# and nothing is written. (Names of fields, functions and parameters are taken: tests/fixtures/small/Fixtures/OddNames.lean.)
#   bash tests/genout/odd-names.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/odd-names"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
M=tests.fixtures.machine.OddTypeName
dev_build $M
for l in ts go py rb java rs; do
  ! leanto gen $M --to $l --out "$d/$l" > "$d/log" 2>&1 || fail "$l: gen took it" "$d/log"
  ! grep -q "host twins:" "$d/log" || fail "$l: an internal error" "$d/log"
  grep -q "«Odd Name».*Rename them" "$d/log" || fail "$l: it doesn't say what to rename" "$d/log"
  [ -z "$(find "$d/$l" -type f 2>/dev/null)" ] || fail "$l: files were written" "$d/log"
done
echo "genout odd names: passed"
