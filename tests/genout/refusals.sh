#!/bin/bash
# What gen says of a type made of itself, and of an exported function that takes a proof: the name, and what to do. Never a crash.
#   bash tests/genout/refusals.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/refusals"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
T=tests.fixtures.machine.RefusedTypes; P=tests.fixtures.machine.RefusedProof; S=tests.fixtures.machine.RefusedShapes; A=tests.fixtures.machine.RefusedArrayMatch
dev_build $T $P $S $A
says() { grep -qF -- "$2" "$1" || fail "it doesn't say: $2" "$1"; }
refused() { # <module> <log>
  local rc=0; leanto gen "$1" --to ts --out "$d/out" > "$2" 2>&1 || rc=$?
  [ $rc = 1 ] || fail "$1: exit $rc, not 1" "$2"
}
refused $T "$d/types.log" & a=$!; refused $P "$d/proof.log" & b=$!; refused $S "$d/shapes.log" & c=$!; wait $a; wait $b; wait $c
for f in isLeaf count; do says "$d/types.log" "error: Fixtures.RefusedTypes.$f: a type made of itself inside of another one that is, too, isn't supported yet"; done
says "$d/types.log" "error: Fixtures.RefusedTypes.same: \`Fixtures.RefusedTypes.instBEqTree.beq\` has no equation in Lean"
says "$d/types.log" "2 of 5 functions"
says "$d/proof.log" "error: Fixtures.RefusedProof.share: \`_h : people ≠ 0\` is a proof, and an exported function can't take one"
says "$d/proof.log" "error: Fixtures.RefusedProof.first: \`h : 0 < xs.length\` is a proof, and an exported function can't take one"
says "$d/proof.log" "1 of 3 functions"
says "$d/shapes.log" "a type with an index is not supported yet: Fixtures.RefusedShapes.Vec"
refused $A "$d/array.log"
for f in inside alone; do says "$d/array.log" "error: Fixtures.RefusedArrayMatch.$f: a \`match\` on the constructor of an array"; done
says "$d/array.log" "match on \`a.toList\`, or read it with \`a.size\`"
[ ! -e "$d/out" ] || fail "a refused gen wrote files" "$d/types.log"
echo "genout refusals: passed"
