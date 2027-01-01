#!/usr/bin/env bash
# A parameter that nothing reads keeps its name, and neither rustc nor clippy has anything to say of it. What the crate allows is said once.
#   bash tests/genout/unused-param.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/unused-param"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
M=tests.fixtures.machine.UnusedParam
dev_build $M
leanto gen $M --to rs --out "$d/rs" > "$d/log" 2>&1 || fail "gen"
(cd "$d/rs" && CARGO_TARGET_DIR="$d/target" RUSTFLAGS="-D warnings" cargo clippy --offline -- -D warnings) > "$d/log" 2>&1 || fail "clippy"
grep -rl '^#!\[allow' "$d/rs/src" > "$d/log"; [ "$(cat "$d/log")" = "$d/rs/src/lib.rs" ] || fail "what is allowed is said in more than one file"
echo "genout unused-param: passed"
