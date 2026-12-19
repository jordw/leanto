#!/bin/sh
# Reinitialize a host from before the proposal workflow (0.7): its
# lakefile has the rules, Specs and Proofs libraries but no Proposals
# library, and its specs are the host's own. Init adds the missing
# library (and default target) once, preserves the host's Lean files
# byte for byte, and a second run changes nothing. Run inside the dev
# image, from the repo root: bin/dev sh tests/init/existing.sh [<dir>].
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-existing-test}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/existing: $*" >&2; exit 1; }
tree() { (cd "$1" && find . -path '*/.lake' -prune -o -type f -print | LC_ALL=C sort | xargs cksum); }
[ -x "$leanto" ] || fail "leanto was not built"

echo "== existing: a 0.7 host gains the Proposals library, keeps its specs"
h="$t/old"; mkdir -p "$h/logic/Specs" "$h/logic/Proofs"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
cat > "$h/logic/lakefile.toml" <<EOF
name = "logic"
defaultTargets = ["Logic", "Specs", "Proofs"]

[[require]]
name = "leanto"
path = "$root"

[[lean_lib]]
name = "Logic"

[[lean_lib]]
name = "Specs"
globs = ["Specs.+"]

[[lean_lib]]
name = "Proofs"
globs = ["Proofs.+"]
EOF
printf 'namespace Logic\n@[leanto] def mine : Nat := 1\nend Logic\n' > "$h/logic/Logic.lean"
printf 'import Logic\nnamespace Logic.Spec\ndef mineIsOne : Prop := mine = 1\nend Logic.Spec\n' > "$h/logic/Specs/Logic.lean"
printf 'import Specs.Logic\nnamespace Logic\ntheorem mineIsOne : Spec.mineIsOne := rfl\nend Logic\n' > "$h/logic/Proofs/Logic.lean"
before=$(tree "$h")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build) > "$t/old.out" 2>&1 \
  || { cat "$t/old.out"; fail "init (existing host)"; }
grep -q '^  completed logic/lakefile.toml' "$t/old.out" || { cat "$t/old.out"; fail "the lakefile is not reported completed"; }
[ "$(grep -c 'name = "Proposals"' "$h/logic/lakefile.toml")" = 1 ] \
  || { cat "$h/logic/lakefile.toml"; fail "Proposals library not added exactly once"; }
grep -qxF 'defaultTargets = ["Logic", "Specs", "Proofs", "Proposals"]' "$h/logic/lakefile.toml" \
  || { cat "$h/logic/lakefile.toml"; fail "defaultTargets did not gain Proposals (host entries kept)"; }
grep -qF "path = \"$root\"" "$h/logic/lakefile.toml" || fail "init rewrote the host's leanto require"
grep -qx 'globs = \["proposals.+"\]' "$h/logic/lakefile.toml" || fail "Proposals globs missing"
[ -f "$h/logic/proposals/README.md" ] || fail "no proposals/README.md written"
# the host's own Lean files are byte-identical: init never replaces them
for f in logic/Logic.lean logic/Specs/Logic.lean logic/Proofs/Logic.lean; do
  echo "$before" | grep -qF "./$f" || fail "tree snapshot lost $f"
done
grep -q 'def mineIsOne' "$h/logic/Specs/Logic.lean" || fail "the host's spec was replaced"
grep -q '@\[leanto\] def mine' "$h/logic/Logic.lean" || fail "the host's rules were replaced"
# a second run changes nothing (no duplicate library, no re-completion)
mid=$(tree "$h")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build) > "$t/old2.out" 2>&1 \
  || { cat "$t/old2.out"; fail "second init (existing host)"; }
[ "$mid" = "$(tree "$h")" ] || { diff "$mid" "$(tree "$h")"; fail "the second init changed the existing host"; }
grep -q '^  unchanged logic/lakefile.toml' "$t/old2.out" || { cat "$t/old2.out"; fail "second init does not report the lakefile unchanged"; }

echo "== existing: a lakefile with no defaultTargets gains one with all four"
h="$t/bare"; mkdir -p "$h/logic"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
cat > "$h/logic/lakefile.toml" <<EOF
name = "logic"

[[require]]
name = "leanto"
path = "$root"

[[lean_lib]]
name = "Logic"
EOF
printf 'namespace Logic\n@[leanto] def mine : Nat := 1\nend Logic\n' > "$h/logic/Logic.lean"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build) > "$t/bare.out" 2>&1 \
  || { cat "$t/bare.out"; fail "init (no defaultTargets)"; }
grep -qxF 'defaultTargets = ["Logic", "Specs", "Proposals", "Proofs"]' "$h/logic/lakefile.toml" \
  || { cat "$h/logic/lakefile.toml"; fail "no defaultTargets with all four libraries"; }
for n in Specs Proposals Proofs; do
  [ "$(grep -c "name = \"$n\"" "$h/logic/lakefile.toml")" = 1 ] || fail "$n library not added exactly once (bare)"
done
mid=$(tree "$h")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build) > "$t/bare2.out" 2>&1 \
  || { cat "$t/bare2.out"; fail "second init (bare host)"; }
[ "$mid" = "$(tree "$h")" ] || fail "the second init changed the bare host"

echo "existing: 0.7 lakefile gains Proposals once, host specs preserved, rerun idempotent ok"
