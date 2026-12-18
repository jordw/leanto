#!/bin/sh
# `--leanto-path` and the path a lakefile.toml requires leanto from (run inside
# the dev image, from the repo root: bin/dev sh tests/init/path.sh [<dir>]; the
# init lane runs it after tests/init/run.sh):
#   sibling  a checkout beside the project: `leanto init` and init.sh write the
#            same lakefile, whose path resolves to the checkout (checked by
#            resolving it, not by its text), and `lake update` accepts it offline
#   cwd      init.sh's relative --leanto-path is relative to the directory the
#            user ran it in, and the lakefile it writes builds the real checkout
#   absolute a lakefile that already requires leanto from an absolute path draws
#            a warning from both, and is not rewritten (init is safe to re-run)
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-path}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/path: $*" >&2; exit 1; }
# the directory a lakefile's `path = "…"` names, resolved from the lakefile's directory
path_of() { sed -n 's/^path = "\(.*\)"$/\1/p' "$1/lakefile.toml" | head -n 1; }
resolved() { (cd "$1" && cd "$(path_of "$1")" && pwd -P); }
warning='requires leanto from'
rev_text='(an absolute path of this machine): other machines and CI cannot build it; commit a git `rev` instead'

echo "== a checkout beside the project: relative, resolved by Lake"
# a stand-in checkout: leanto's own lakefile (Lake reads it; nothing is built)
mkdir -p "$t/sib/app" "$t/sib/leanto"
cp "$root/lakefile.toml" "$t/sib/leanto/"
echo '{"name": "shop", "private": true}' > "$t/sib/app/package.json"
(cd "$t/sib/app" && "$leanto" init --leanto-path ../leanto --no-build --lang ts) > "$t/sib.out" 2>&1 \
  || { cat "$t/sib.out"; fail "leanto init (sibling)"; }
p=$(path_of "$t/sib/app/logic")
case "$p" in /*) fail "the sibling's path is absolute: $p";; esac
[ "$(resolved "$t/sib/app/logic")" = "$(cd "$t/sib/leanto" && pwd -P)" ] \
  || { cat "$t/sib/app/logic/lakefile.toml"; fail "the sibling's path does not reach the checkout"; }
if grep -qF "$warning" "$t/sib.out"; then cat "$t/sib.out"; fail "a warning for a relative path"; fi
(cd "$t/sib/app/logic" && lake update) > "$t/sib-update.out" 2>&1 || { cat "$t/sib-update.out"; fail "lake update (sibling)"; }
# init.sh writes the lakefile's [[require]] before it runs lake exe (the
# stand-in cannot be built, so that step fails); leanto init adds the libraries
# after it. So the require block is what is compared, as run.sh does for pins
mkdir -p "$t/sib/app2" && echo '{"name": "shop", "private": true}' > "$t/sib/app2/package.json"
(cd "$t/sib/app2" && sh "$root/init.sh" --yes --leanto-path ../leanto --no-build) > "$t/sib2.out" 2>&1 || true
grep -qF 'init.sh: running lake exe' "$t/sib2.out" || { cat "$t/sib2.out"; fail "init.sh (sibling) did not reach its lakefile's end"; }
require() { sed -n '/^\[\[require\]\]/,/^path = /p' "$1/logic/lakefile.toml"; }
[ "$(require "$t/sib/app")" = "$(require "$t/sib/app2")" ] \
  || { require "$t/sib/app"; require "$t/sib/app2"; fail "init.sh and leanto init write different requires (sibling)"; }
[ -n "$(require "$t/sib/app")" ] || fail "no [[require]] of leanto in the sibling's lakefile"
if grep -qF "$warning" "$t/sib2.out"; then cat "$t/sib2.out"; fail "init.sh: a warning for a relative path"; fi

echo "== init.sh: a relative --leanto-path is relative to where the user ran it"
mkdir -p "$t/cwd/app" && ln -s "$root" "$t/cwd/leanto"
echo '{"name": "shop", "private": true}' > "$t/cwd/app/package.json"
(cd "$t/cwd/app" && sh "$root/init.sh" --yes --leanto-path ../leanto --no-build) > "$t/cwd.out" 2>&1 \
  || { cat "$t/cwd.out"; fail "init.sh (relative --leanto-path)"; }
[ "$(resolved "$t/cwd/app/logic")" = "$(cd "$root" && pwd -P)" ] \
  || { cat "$t/cwd/app/logic/lakefile.toml"; fail "the lakefile does not reach the checkout"; }
if grep -qF "$warning" "$t/cwd.out"; then cat "$t/cwd.out"; fail "a warning for a relative path (cwd)"; fi
before=$(cksum < "$t/cwd/app/logic/lakefile.toml")
(cd "$t/cwd/app" && "$leanto" init --no-build --lang ts) > "$t/cwd2.out" 2>&1 || { cat "$t/cwd2.out"; fail "second leanto init (cwd)"; }
[ "$before" = "$(cksum < "$t/cwd/app/logic/lakefile.toml")" ] || fail "a second run rewrote the lakefile (cwd)"

echo "== an absolute path in an existing lakefile: a warning from both, not rewritten"
abs="$t/sib/leanto"
for d in app app2; do
  mkdir -p "$t/abs/$d/logic" && echo '{"name": "shop", "private": true}' > "$t/abs/$d/package.json"
  printf 'name = "logic"\ndefaultTargets = ["Logic", "Specs", "Proposals", "Proofs"]\n\n[[require]]\nname = "leanto"\npath = "%s"\n\n[[lean_lib]]\nname = "Logic"\n\n[[lean_lib]]\nname = "Specs"\n\n[[lean_lib]]\nname = "Proposals"\n\n[[lean_lib]]\nname = "Proofs"\n' "$abs" > "$t/abs/$d/logic/lakefile.toml"
done
before=$(cksum < "$t/abs/app/logic/lakefile.toml")
(cd "$t/abs/app" && "$leanto" init --leanto-path ../../sib/leanto --no-build --lang ts) > "$t/abs.out" 2>&1 \
  || { cat "$t/abs.out"; fail "leanto init (absolute)"; }
grep -qF "leanto init: warning: lakefile.toml $warning $abs $rev_text" "$t/abs.out" \
  || { cat "$t/abs.out"; fail "leanto init: no warning for an absolute path"; }
[ "$before" = "$(cksum < "$t/abs/app/logic/lakefile.toml")" ] || fail "leanto init rewrote a lakefile that requires leanto"
# a plain init.sh rerun (no --leanto-path/--ref: no explicit upgrade) keeps
# the absolute pin and warns; an explicit --leanto-path would rewrite it
(cd "$t/abs/app2" && sh "$root/init.sh" --yes --no-build) > "$t/abs2.out" 2>&1 || true
grep -qF "init.sh: warning: lakefile.toml $warning $abs $rev_text" "$t/abs2.out" \
  || { cat "$t/abs2.out"; fail "init.sh: no warning for an absolute path"; }
[ "$before" = "$(cksum < "$t/abs/app2/logic/lakefile.toml")" ] || fail "init.sh rewrote a lakefile that requires leanto"

echo "== an absolute path of another package is not leanto's: no warning"
mkdir -p "$t/other/app/logic" && echo '{"name": "shop", "private": true}' > "$t/other/app/package.json"
printf 'name = "logic"\ndefaultTargets = ["Logic", "Specs", "Proofs"]\n\n[[require]]\nname = "other"\npath = "/opt/not-leanto"\n\n[[require]]\nname = "leanto"\npath = "../../../sib/leanto"\n\n[[lean_lib]]\nname = "Logic"\n\n[[lean_lib]]\nname = "Specs"\n\n[[lean_lib]]\nname = "Proofs"\n' > "$t/other/app/logic/lakefile.toml"
(cd "$t/other/app" && "$leanto" init --leanto-path ../../sib/leanto --no-build --lang ts) > "$t/other.out" 2>&1 \
  || { cat "$t/other.out"; fail "leanto init (another absolute path)"; }
if grep -qF "$warning" "$t/other.out"; then cat "$t/other.out"; fail "leanto init: a warning for another package's path"; fi
(cd "$t/other/app" && sh "$root/init.sh" --yes --no-build) > "$t/other2.out" 2>&1 || true
if grep -qF "$warning" "$t/other2.out"; then cat "$t/other2.out"; fail "init.sh: a warning for another package's path"; fi

echo "init: --leanto-path (sibling: relative, Lake resolves it; cwd-relative in init.sh; absolute warns, never rewrites)"
