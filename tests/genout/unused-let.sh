#!/usr/bin/env bash
# A `let` that nothing reads, by way of another such one too, is not in the code: the strictest settings of each language take it.
#   bash tests/genout/unused-let.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/unused-let"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
M=tests.fixtures.machine.UnusedLet
dev_build $M
for l in ts py rb go java rs; do leanto gen $M --to $l --out "$d/$l" --compile > "$d/log" 2>&1 || fail "gen $l"; done
(cd "$d/ts" && tsc --noEmit --strict --noUnusedLocals --noUnusedParameters --target es2022 --module nodenext --moduleResolution nodenext \
  --allowImportingTsExtensions tests/fixtures/machine/UnusedLet.ts) > "$d/log" 2>&1 || fail "tsc"
# (`ruby -wc` says so of a variable that nothing reads; Go's `_ =` is what gen would write for one)
find "$d/rb" -name 'unused_let.rb' -exec ruby -wc {} \; > "$d/log" 2>&1; ! grep -q 'assigned but unused' "$d/log" || fail "ruby -w"
find "$d/go" -name '*.go' -path '*unused*' -exec cat {} + > "$d/log"; ! grep -q '_ = ' "$d/log" || fail "go: a value that nothing reads"
(cd "$d/rs" && RUSTFLAGS="-D warnings" CARGO_TARGET_DIR="$d/target" cargo check --offline) > "$d/log" 2>&1 || fail "cargo"
echo "genout unused-let: passed"
