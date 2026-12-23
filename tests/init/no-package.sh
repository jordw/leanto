#!/bin/sh
# leanto init --lang ts in a folder without a package.json: init writes one, so that the commands its next steps name are there, and
# a second init leaves it.
#   sh tests/init/no-package.sh [scratch]   (lane init)
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-no-package-test}"
rm -rf "$t" && mkdir -p "$t/host"
h="$t/host"
fail() { echo "no-package: $*" >&2; cat "$t"/*.out >&2; exit 1; }
init() { (cd "$h" && "$root/.lake/build/bin/leanto" init --lang ts --leanto-path "$root"); }
init > "$t/init.out" 2>&1 || fail "leanto init"
grep -q 'created *package.json' "$t/init.out" || fail "init doesn't say that it wrote package.json"
step=$(sed -n 's/^  1\. Generate the code: `\(.*\)`$/\1/p' "$t/init.out")
[ -n "$step" ] || fail "no first step"
(cd "$h" && $step) > "$t/gen.out" 2>&1 || fail "the first step: $step"
[ -f "$h/src/logic/Logic/Api.ts" ] || fail "$step wrote no code"
cp "$h/package.json" "$t/before"
init > "$t/again.out" 2>&1 || fail "a second init"
cmp -s "$h/package.json" "$t/before" || fail "a second init changed package.json"
echo "no-package: init writes a package.json with its scripts, and its first step works"
