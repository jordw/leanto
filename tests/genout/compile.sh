#!/usr/bin/env bash
# gen --compile: the language's own compiler reads the files before they are written, with those of a model that they use; one that isn't
# there, or refuses them, and nothing is written. Without it gen says that no compiler has read them.
#   bash tests/genout/compile.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/compile"; rm -rf "$d"; mkdir -p "$d/lean" "$d/bin"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
export LEANTO_GEN_CACHE_DIR="$d/cache" CARGO_TARGET_DIR="$d/target"
cp -r tests/projects/cases/P1A tests/projects/cases/P1B "$d/lean/"; cp lean-toolchain "$d/lean/"
python tests/projects/make.py "$d/lean" /work
cd "$d/lean"; lake build -q leanto/leanto P1A P1B > "$d/log" 2>&1 || fail "lake build" "$d/log"
gen() { lake env /work/.lake/build/bin/leanto gen "$@"; }
to() { for l in ts py rb go java rs; do printf -- '--to %s --out %s/%s ' $l "$1" $l; done; }
gen P1A.Api $(to "$d/gen") --compile > "$d/log" 2>&1 || fail "the first model" "$d/log"
gen P1B.Api $(to "$d/gen") --compile > "$d/log" 2>&1 || fail "a model that uses another" "$d/log"
[ "$(grep -c 'code compiles$' "$d/log")" = 6 ] || fail "it doesn't say of each language that it compiles" "$d/log"
! grep -q "no compiler has read it" "$d/log" || fail "it says that no compiler has read it" "$d/log"
[ -s "$d/gen/ts/P1B/Api.ts" ] || fail "nothing was written" "$d/log"
gen P1A.Api --to ts --out "$d/plain" > "$d/log" 2>&1 || fail "without --compile" "$d/log"
grep -q "no compiler has read it (--compile" "$d/log" || fail "it doesn't say that no compiler has read it" "$d/log"
# a compiler that isn't there, and one that says no: from the cache too, where the module's files are by now
for t in lake lean leanto elan git; do p="$(command -v $t || true)"; [ -z "$p" ] || ln -s "$p" "$d/bin/$t"; done
refused() { # refused <what it says>
  if PATH="$d/bin:/usr/bin:/bin" gen P1A.Api --to go --out "$d/no" --compile > "$d/log" 2>&1; then fail "it takes: $1" "$d/log"; fi
  grep -q -- "$1" "$d/log" || fail "it doesn't say: $1" "$d/log"
  [ -z "$(find "$d/no" -type f 2>/dev/null)" ] || fail "it wrote files ($1)" "$d/log"
}
if ! PATH="$d/bin:/usr/bin:/bin" command -v go > /dev/null; then refused "--compile needs go, which is neither on PATH"; fi
printf '#!/bin/sh\necho "api.go:1:1: no such thing"; exit 1\n' > "$d/bin/go"; chmod +x "$d/bin/go"
refused "go doesn't take the Go code. Nothing was written"
grep -q "api.go:1:1: no such thing" "$d/log" || fail "it doesn't say what the compiler said" "$d/log"
echo "genout compile: passed"
