#!/bin/bash
# What gen says when it refuses: why a spec that mentions a function doesn't count, and what couldn't be done, in which language.
#   bash tests/genout/messages.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/messages"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
M=tests.fixtures.machine.RefusedMessages; O=tests.fixtures.machine.RefusedOne
dev_build $M $O
for gate in one all; do
  if leanto gen $M --to ts --out "$d/a" --proofs $M --require-spec=$gate > "$d/$gate.log" 2>&1; then fail "a spec that only assumes something counted" "$d/$gate.log"; fi
  grep -q "RefusedMessages.Spec.spendLess: only a hypothesis" "$d/$gate.log" || fail "$gate: it doesn't say why the spec doesn't count" "$d/$gate.log"
done
to() { local a=(); for l in "$@"; do a+=(--to "$l" --out "$d/$l"); done; leanto gen $O "${a[@]}"; }
if to ts py rs > "$d/many.log" 2>&1; then fail "a for loop with a proof was translated" "$d/many.log"; fi
grep -q "error: Fixtures.RefusedOne.total: " "$d/many.log" || fail "it doesn't name the function" "$d/many.log"
grep -q "1 of 2 functions can be translated, to any language; nothing written (TypeScript, Python, Rust)" "$d/many.log" || fail "it blames one language" "$d/many.log"
if to py > "$d/one.log" 2>&1; then fail "a for loop with a proof was translated" "$d/one.log"; fi
grep -q "1 of 2 functions proved from Lean to Python; nothing written" "$d/one.log" || fail "one language: it doesn't name it" "$d/one.log"
[ -z "$(find "$d" -name '*.ts' -o -name '*.py' -o -name '*.rs')" ] || fail "a refused gen wrote files" "$d/many.log"
echo "genout messages: passed"
