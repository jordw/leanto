#!/bin/bash
# What gen says of the functions that aren't loops: in each function's comment and as a note, the argument that says how deep it
# goes; nothing of loops, maps and merge sorts; and the same from the cache.
#   bash tests/genout/deep.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/deep"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
F=tests.fixtures.small.Fixtures.RecursiveTypes
dev_build $F Examples.SplitBill Examples.Cart Examples.Raft
gen() { leanto gen "$1" --to "$2" --out "$d/$3" > "$d/$3.log" 2>&1 || fail "gen $1 --to $2" "$d/$3.log"; }
says() { grep -rqF -- "$2" "$d/$1" || fail "$1 doesn't say: $2" "$d/$1.log"; }
silent() { if grep -rqF -- "$2" "$d/$1" "$d/$1.log"; then fail "$1 says: $2" "$d/$1.log"; fi; }
gen Examples.SplitBill ts split & a=$!; gen $F ts ts & b=$!; gen $F rs rs & c=$!; gen $F java java & e=$!; gen Examples.Cart ts cart & f=$!; gen Examples.Raft ts raft & g=$!
for p in $a $b $c $e $f $g; do wait $p; done
says split 'Not a loop: `split` calls itself as deep as `people` makes it.'
says split.log 'note: `split` calls itself as deep as `people` makes it.'
says ts 'Not a loop: `depth` calls itself as deep as `a` makes it.'
says ts 'Not a loop: what checks `t` calls itself as deep as `t` goes.'
says ts 'a stack overflow is an error.'
says rs 'Not a loop: what frees `t` calls itself as deep as `t` goes.'
says rs 'a stack overflow ends the process.'
silent java 'what checks'
silent cart 'Not a loop'; silent cart 'note: not every'
silent raft 'Not a loop'
cp "$d/split.log" "$d/first.log"
gen Examples.SplitBill ts split
diff <(grep '^note' "$d/first.log") <(grep '^note' "$d/split.log") || fail "the cache's notes are others" "$d/split.log"
echo "genout deep: passed"
