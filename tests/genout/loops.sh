#!/bin/bash
# What is written for a `for`, and the names of the helpers, in six languages (tests/fixtures/machine/LoopNames.lean): public
# functions keep their names, Lean's own `ForInStep` is in no file, and clippy has nothing to say. Loops that leanto doesn't have
# are refused with what to write.
#   bash tests/genout/loops.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/loops"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; exit 1; }
F=tests.fixtures.machine
dev_build $F.LoopNames $F.RefusedLoops
leanto gen $F.LoopNames $(for l in ts go py rb java rs; do echo "--to $l --out $d/$l"; done) > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
! grep -rI "ForInStep\|for_in_step" "$d"/{ts,go,py,rb,java,rs} || fail "a file has ForInStep"
has() { grep -rqE "$2" "$d/$1" || fail "$1: no $2"; }
for f in sum first split; do
  has ts "^export function $f\("; has py "^def $f\("; has rb "def $f\("; has java "public static .* $f\("; has rs "^pub fn $f\("; has go "^func ${f^}\("
done
for f in sumLoop:sum_loop splitOnto:split_onto; do
  c="${f%:*}"; s="${f#*:}"
  has ts "^export function $c\("; has py "^def $s\("; has rb "def self\.$s:"; has java "public static .* $c\("; has rs "^pub fn $s\("; has go "^func ${c^}\("
done
(cd "$d/rs" && cargo clippy -q --color never -- -D warnings) || fail "clippy"
! leanto gen $F.RefusedLoops --to ts --out "$d/refused" > "$d/log" 2>&1 || fail "loops that leanto doesn't have were taken"
grep -q 'isWhile: `while` and `repeat` aren.t supported' "$d/log" && grep -q 'besideRange: .*write the range as' "$d/log" || { cat "$d/log"; fail "what the refusals say"; }
echo "genout loops: passed"
