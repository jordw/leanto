#!/bin/bash
# What gen says of the functions that aren't loops: in each function's comment and as a note, the argument that says how deep it
# goes; nothing of loops, maps and merge sorts; and the same from the cache.
#   bash tests/genout/deep.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/deep"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
F=tests.fixtures.small.Fixtures.RecursiveTypes; S=tests.fixtures.small.Fixtures.RecursiveShapes; N=tests.fixtures.small.Fixtures.NestedTypes
dev_build $F $S $N Examples.SplitBill Examples.Cart Examples.Raft
gen() { leanto gen "$1" --to "$2" --out "$d/$3" > "$d/$3.log" 2>&1 || fail "gen $1 --to $2" "$d/$3.log"; }
says() { grep -rqF -- "$2" "$d/$1" || fail "$1 doesn't say: $2" "$d/$1.log"; }
silent() { if grep -rqF -- "$2" "$d/$1" "$d/$1.log"; then fail "$1 says: $2" "$d/$1.log"; fi; }
gen Examples.SplitBill ts split & a=$!; gen $F ts ts & b=$!; gen $F rs rs & c=$!; gen $F java java & e=$!; gen Examples.Cart ts cart & f=$!; gen Examples.Raft ts raft & g=$!
gen $S rs shapes & h=$!; gen $S py shapespy & i=$!; gen $N ts nested & j=$!
for p in $a $b $c $e $f $g $h $i $j; do wait $p; done
# (it calls itself for the rest of the list that it makes)
silent split 'Not a loop'
says ts.log 'note: `depth` calls itself as deep as its `a` makes it.'
says ts 'Not a loop: `depth` calls itself as deep as its `a` makes it.'
# (a loop checks what is made of fields; what is made of lists of itself is gone through by calls)
silent ts 'what checks'
says nested 'Not a loop: what converts and checks `c` of `count` calls itself as deep as `c` goes.'
says ts 'a stack overflow is an error.'
says rs 'Not a loop: what frees `t` of `insert` calls itself as deep as `t` goes.'
says rs 'a stack overflow ends the process.'
says ts 'Not a loop: what converts the result of `swap` calls itself as deep as the result goes.'
# (what no caller passes: a loop makes it, and Rust frees it)
says shapes 'Not a loop: what frees a `Tree` that `grow` has calls itself as deep as the `Tree` goes.'
# (the call is inside of an operation's argument)
says shapespy 'Not a loop: `weigh` calls itself as deep as its `a` makes it.'
silent java 'what checks'
silent cart 'Not a loop'; silent cart 'note: not every'
silent raft 'Not a loop'
cp "$d/ts.log" "$d/first.log"
gen $F ts ts
diff <(grep '^note' "$d/first.log") <(grep '^note' "$d/ts.log") || fail "the cache's notes are others" "$d/ts.log"
echo "genout deep: passed"
