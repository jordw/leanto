#!/usr/bin/env bash
# A type called List compiles in each language beside the language's own; so does an argument whose name TypeScript has for itself.
#   bash tests/genout/own-list.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/own-list"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
M=tests.fixtures.machine.OwnList
dev_build $M
for l in ts py rb go java rs; do leanto gen $M --to $l --out "$d/$l" --compile > "$d/log" 2>&1 || fail "gen $l"; done
cp lean-toolchain "$d/"; lp="$(cd dev && lake env printenv LEAN_PATH)"
for x in package await BigInt; do
  printf 'import Leanto\nnamespace Words\n@[leanto] def weigh (%s : Nat) : Nat := %s + 1\nend Words\n' $x $x > "$d/Words.lean"
  (cd "$d" && LEAN_PATH="$lp" lean -o Words.olean Words.lean)
  LEAN_PATH="$lp:$d" /work/.lake/build/bin/leanto gen Words --to ts --out "$d/w" --compile > "$d/log" 2>&1 || fail "an argument called $x"
done
echo "genout own-list: passed"
