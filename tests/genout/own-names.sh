#!/bin/bash
# Types of a model's own whose names are taken: by leanto for Lean's pairs, and by another model's type in the same output. And a type
# that Rust doesn't have.
#   bash tests/genout/own-names.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/own-names"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; [ -z "${2:-}" ] || cat "$2"; exit 1; }
F=tests.fixtures.machine
dev_build $F.OwnPair $F.OnlyParameter
dev_build $F.SameNameOne; dev_build $F.SameNameTwo

leanto gen $F.OwnPair --to ts --out "$d/pair" > "$d/log" 2>&1 || true
for f in both alone; do grep -q "error: $f: \`Pair\` is the name that leanto has" "$d/log" || fail "$f: a type named Pair was taken" "$d/log"; done
! grep -q "error: .*\(inside\|make\)" "$d/log" || fail "a Pair in a namespace was refused" "$d/log"

leanto gen $F.SameNameOne --to ts --out "$d/ts" > "$d/log" 2>&1 || fail "one" "$d/log"
leanto gen $F.SameNameTwo --to ts --out "$d/ts" > "$d/log" 2>&1 || fail "two" "$d/log"
echo '{"type":"module"}' > "$d/package.json"
cat > "$d/main.mts" <<'M'
import assert from "node:assert/strict";
import * as one from "./ts/tests/fixtures/machine/SameNameOne.ts";
import * as two from "./ts/tests/fixtures/machine/SameNameTwo.ts";
const s = one.keepOne({ count: -5n, log: [] });
assert.throws(() => two.nextTwo(s), /^TypeError: nextTwo: s: expected /);
assert.throws(() => two.keepTwo({ count: -5n, log: [] }), /^TypeError: keepTwo: s: expected /);
assert.equal(one.nextOne(s), one.nextOne({ count: -5n, log: [] }));
M
node "$d/main.mts" || fail "a State of one model was taken for the other's"

! leanto gen $F.OnlyParameter --to rs --out "$d/rs" > "$d/log" 2>&1 || fail "Rust: a type without a value of its parameter was taken" "$d/log"
grep -q "no field has a value of its parameter" "$d/log" || fail "what is said of the parameter" "$d/log"
leanto gen $F.OnlyParameter --to java --out "$d/onlyj" > "$d/log" 2>&1 || fail "Java: a type without a value of its parameter" "$d/log"
mkdir -p "$d/onlyc"; javac -Xlint:all -Werror -d "$d/onlyc" $(find "$d/onlyj" -name '*.java')
leanto gen $F.OnlyParameter --to ts --out "$d/only" > "$d/log" 2>&1 || fail "the other languages have such a type" "$d/log"
echo "genout own names: passed"
