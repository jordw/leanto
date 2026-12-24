#!/bin/bash
# A gen of a model that uses another proves what it uses of it with its own, and not the other model by itself: that was its gen's work.
# (That the other's file is what gen writes for it is still asked: tests/genout/tamper.sh.)
#   bash tests/genout/dependency.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/dependency"; rm -rf "$d"; mkdir -p "$d"
export LEANTO_GEN_CACHE_DIR="$d/cache"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
B=tests.fixtures.small.Fixtures.Models.B.Api; A=tests.fixtures.small.Fixtures.Models.A.Api
dev_build $A $B
gen() { SMALL_TIME="$d/$2.time" leanto gen $1 --to ts --out "$d/ts" --to rb --out "$d/rb" > "$d/$2.log" 2>&1 || fail "gen of $1" "$d/$2.log"; }
proofs() { [ "$(grep -c "functions to the file's text" "$d/$1.time")" = "$2" ] || fail "$1: not $2 proofs of a file" "$d/$1.time"; }
gen $B b; proofs b 2
gen $A a; proofs a 2
gen $A again; proofs again 0
grep -q "proved before on these exact inputs" "$d/again.log" || fail "the cache isn't used" "$d/again.log"
echo "genout dependency: passed"
