#!/bin/sh
# leanto init sets a project up for one language: two are refused, with where to add the other, and nothing is written.
#   sh tests/init/two-langs.sh [scratch]   (lane init)
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-two-langs-test}"
rm -rf "$t" && mkdir -p "$t/host"
fail() { echo "two-langs: $*" >&2; cat "$t"/*.out >&2; exit 1; }
if (cd "$t/host" && "$root/.lake/build/bin/leanto" init --lang ts --lang py --leanto-path "$root") > "$t/init.out" 2>&1; then fail "init took two languages"; fi
grep -q "init sets a project up for one language. Give it the first, then add py in leanto.toml" "$t/init.out" || fail "it doesn't say how to add the other"
[ -z "$(ls -A "$t/host")" ] || fail "it wrote something"
echo "two-langs: refused, with how to add the second"
