#!/usr/bin/env bash
# leanto.toml's crate-name names the crate that the models' Rust is, a name that Rust doesn't take is refused; of several --lang of
# `leanto api` (the project's, and then the user's) the last counts.
#   bash tests/models/crate-name.sh <scratch>   (lane models)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/crate-name"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
export LEANTO_GEN_CACHE_DIR="$d/cache"
cp lean-toolchain "$d/"
for m in Cart Till; do
  mkdir "$d/$m"
  printf 'import Leanto\nnamespace %s\n@[leanto] def twice (n : Nat) : Nat := 2 * n\nend %s\n' $m $m > "$d/$m/Api.lean"
  printf 'import %s.Api\nnamespace %s.Spec\ndef twiceIs : Prop := ∀ n, twice n = n + n\nend %s.Spec\n' $m $m $m > "$d/$m/Spec.lean"
  printf 'import %s.Spec\ntheorem %s.twiceIs : %s.Spec.twiceIs := fun n => Nat.two_mul n\n' $m $m $m > "$d/$m/Proof.lean"
done
{ printf 'name = "shop"\n[[require]]\nname = "leanto"\npath = "/work"\n'; for m in Cart Till; do printf '[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n' $m $m; done; } > "$d/lakefile.toml"
toml() { printf '[out]\nrs = "gen/rs"\n[defaults]\ntargets = ["rs"]\n%s\n' "$1" > "$d/leanto.toml"; }
cd "$d"; lake build -q leanto/leanto Cart Till Cart.Proof Till.Proof > log 2>&1 || fail "lake build"
run() { lake env /work/.lake/build/bin/leanto "$@"; }
toml 'crate-name = "shop-logic"'
run models update > log 2>&1 || fail "models update"
grep -q '^name = "shop-logic"' gen/rs/Cargo.toml || { cat gen/rs/Cargo.toml; fail "the crate has another name"; }
toml ''
run models update > log 2>&1 || fail "models update without crate-name"
grep -q '^name = "shop-logic"' gen/rs/Cargo.toml || { cat gen/rs/Cargo.toml; fail "a crate that is there lost its name"; }
toml 'crate-name = "1 shop"'
if run models update > log 2>&1; then fail "a crate can be called 1 shop"; fi
grep -q "crate-name.*a crate's name is of ASCII letters" log || fail "it doesn't say what a crate's name is"
toml ''
run api --lang rs --lang py Cart > log 2>&1 || fail "api with two --lang"
grep -q "def twice(n: int) -> int" log || fail "api: the last --lang doesn't count"
echo "models crate-name: passed"
