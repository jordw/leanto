#!/usr/bin/env bash
# `leanto verify` proves again what gen wrote, never from the cache, with the kernel's checks; and tells when a file isn't it: the
# code, the runtime beside it, a comment, one that is missing, one that is left over.
set -euo pipefail
base="${1:?usage: bash tests/genout/verify.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/genout-verify"; rm -rf "$d"; mkdir -p "$d"
export LEANTO_GEN_CACHE_DIR="$d/cache"
fail() { echo "FAIL: $*" >&2; exit 1; }
M=tests.fixtures.small.Fixtures.Models.B.Api
run() { local c=$1; shift; (cd dev && env -u LEANTO_KERNEL lake exe leanto --root .. "$c" $M "$@"); }
O=(--to py --out "$d/a/py" --to rs --out "$d/a/rs" --emit-schema "$d/a/schema.json")
run gen "${O[@]}" > "$d/gen.log" 2>&1 || { cat "$d/gen.log"; exit 1; }
cp -r "$d/a" "$d/was"
run verify "${O[@]}" > "$d/ok.log" 2>&1 || { cat "$d/ok.log"; fail "what gen wrote doesn't verify"; }
! grep -q "proved before" "$d/ok.log" || fail "verify used the cache"
diff -r "$d/a" "$d/was" || fail "verify wrote something"
if (cd dev && LEANTO_KERNEL=skip lake exe leanto --root .. verify $M "${O[@]}") > "$d/skip.log" 2>&1; then fail "verify without the kernel's checks"; fi
grep -q "unset LEANTO_KERNEL" "$d/skip.log" || fail "refused, but not for LEANTO_KERNEL"
# all at once, since each is told by itself
py="$(find "$d/a/py" -name api.py)"; ini="$(dirname "$py")/__init__.py"
echo "# more" >> "$py"; echo "x = 1" >> "$d/a/py/rt.py"; rm "$ini"; echo "// more" >> "$d/a/rs/src/num.rs"; echo " " >> "$d/a/schema.json"
printf 'left.py\t%s\n' "$M" >> "$d/a/py/.leanto-files"; cp -r "$d/a" "$d/changed"
if run verify "${O[@]}" > "$d/bad.log" 2>&1; then fail "verify took changed files"; fi
for f in "$py" "$d/a/py/rt.py" "$ini" "$d/a/rs/src/num.rs" "$d/a/schema.json" "$d/a/py/left.py"; do
  grep -qF "$f" "$d/bad.log" || { cat "$d/bad.log"; fail "verify doesn't name $f"; }
done
[ "$(grep -c '^error:' "$d/bad.log")" = 6 ] || { cat "$d/bad.log"; fail "verify names another number of files than were changed"; }
diff -r "$d/a" "$d/changed" || fail "verify wrote something"
echo "verify: what gen wrote is proved again; each changed, missing or extra file is told"
