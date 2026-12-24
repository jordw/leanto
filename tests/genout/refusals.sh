#!/bin/bash
# What gen says of a type made of itself, and of an exported function that takes a proof: the name, and what to do. Never a crash.
#   bash tests/genout/refusals.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/refusals"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
T=tests.fixtures.machine.RefusedTypes; P=tests.fixtures.machine.RefusedProof; S=tests.fixtures.machine.RefusedShapes
dev_build $T $P $S
says() { grep -qF -- "$2" "$1" || fail "it doesn't say: $2" "$1"; }
refused() { # <module> <log>
  local rc=0; leanto gen "$1" --to ts --out "$d/out" > "$2" 2>&1 || rc=$?
  [ $rc = 1 ] || fail "$1: exit $rc, not 1" "$2"
}
refused $T "$d/types.log" & a=$!; refused $P "$d/proof.log" & b=$!; refused $S "$d/shapes.log" & c=$!; wait $a; wait $b; wait $c
no="a type made of itself inside of another type is not supported yet: Fixtures.RefusedTypes"
for f in isLeaf:Category count:Category stops:Step; do says "$d/types.log" "error: Fixtures.RefusedTypes.${f%:*}: $no.${f#*:}"; done
says "$d/types.log" "error: Fixtures.RefusedTypes.isAlways: $no."
says "$d/types.log" "2 of 6 functions"
says "$d/proof.log" "error: Fixtures.RefusedProof.share: \`_h : people ≠ 0\` is a proof, and an exported function can't take one"
says "$d/proof.log" "error: Fixtures.RefusedProof.first: \`h : 0 < xs.length\` is a proof, and an exported function can't take one"
says "$d/proof.log" "1 of 3 functions"
says "$d/shapes.log" "a type with an index is not supported yet: Fixtures.RefusedShapes.Vec"
says "$d/shapes.log" "isTip: its lists can't be converted for the host with a proof. That isn't supported yet for lists inside of a type that has both"
[ ! -e "$d/out" ] || fail "a refused gen wrote files" "$d/types.log"
echo "genout refusals: passed"
