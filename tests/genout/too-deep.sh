#!/bin/bash
# A function whose expressions are inside one another more than leanto follows: gen names it and says why, and takes one that is less deep.
#   bash tests/genout/too-deep.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/too-deep"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
M=tests.fixtures.machine.TooDeep; N=tests.fixtures.machine.NotTooDeep
dev_build $M $N
for l in ts go; do
  if leanto gen $M --to $l --out "$d/$l" > "$d/$l.log" 2>&1; then fail "$l: gen took it" "$d/$l.log"; fi
  grep -q 'has expressions inside one another more than leanto follows' "$d/$l.log" || fail "$l: it doesn't say why" "$d/$l.log"
done
leanto gen $N $(for l in ts py rb go java rs; do echo "--to $l --out $d/not/$l"; done) --compile > "$d/not.log" 2>&1 || fail "gen refused what is less deep" "$d/not.log"
echo "genout too-deep: passed"
