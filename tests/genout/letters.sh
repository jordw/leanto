#!/bin/bash
# Names with letters beyond ASCII: each language's compiler takes them, of types too. In Ruby a type's name is refused, since its checker of
# types (rbs) can't read one.
#   bash tests/genout/letters.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/letters"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
M=tests.fixtures.machine.Umlauts; F=tests.fixtures.machine.UmlautFields
dev_build $M $F
to() { for l in "${@:2}"; do printf -- '--to %s --out %s/%s ' "$l" "$1" "$l"; done; }
leanto gen $M $(to "$d/types" ts py go java rs) --compile > "$d/log" 2>&1 || fail "types" "$d/log"
leanto gen $F $(to "$d/fields" ts py rb go java rs) --compile > "$d/log" 2>&1 || fail "fields, parameters and functions" "$d/log"
! leanto gen $M --to rb --out "$d/rb" > "$d/log" 2>&1 || fail "Ruby took a type's name that rbs can't read" "$d/log"
grep -q "«Maß».*Rename them" "$d/log" || fail "it doesn't say what to rename" "$d/log"
[ -z "$(find "$d/rb" -type f 2>/dev/null)" ] || fail "files were written" "$d/log"
# a module's name, which is a path: TypeScript, Python and Java take it
S=tests.fixtures.machine.Straße; dev_build "$S"
leanto gen $S $(to "$d/module" ts py java) --compile > "$d/log" 2>&1 || fail "a module" "$d/log"
for l in go rs rb; do
  ! leanto gen $S --to $l --out "$d/no/$l" > "$d/log" 2>&1 || fail "$l took a module's name that it can't have" "$d/log"
  grep -q "«Straße».*rename the module" "$d/log" || fail "$l: it doesn't say what to rename" "$d/log"
done
echo "genout letters: passed"
