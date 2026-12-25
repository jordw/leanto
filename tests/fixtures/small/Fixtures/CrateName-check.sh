#!/usr/bin/env bash
# The name of the crate that `gen --to rs` writes: of a `Foo.Api` model it is `foo`, `--crate-name` says another (the gen cache and
# `leanto verify` know of it), and what Cargo wouldn't take is refused. The names by the module's parts alone: tests/lean/CrateName.lean.
# Usage: CrateName-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
mkdir -p "$1/crate-name"
work="$(cd "$1/crate-name" && pwd)"; rm -rf "${work:?}"/*
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
M=tests.fixtures.small.Fixtures.CrateName.Api
B=tests.fixtures.small.Fixtures.Models.B.Api
export LEANTO_GEN_CACHE_DIR="$work/cache"
gen() { (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen "$@") > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }; }
verify() { (cd "$root/dev" && env -u LEANTO_KERNEL ../bin/slot lake exe leanto --root .. verify "$@") > "$work/log" 2>&1; }
fail() { echo "crate name FAIL: $*"; cat "$work/log"; exit 1; }
named() { grep -qx "name = \"$2\"" "$1/Cargo.toml" || fail "$1/Cargo.toml: not named $2: $(grep '^name' "$1/Cargo.toml")"; }
(cd "$root/dev" && lake build -q $M $B)

gen $M --to rs --out "$work/rs"; named "$work/rs" crate_name
# the same gen with another name, on the same cache
gen $M --to rs --out "$work/rs" --crate-name my-Crate_2; named "$work/rs" my-Crate_2
(cd "$work/rs" && CARGO_TARGET_DIR="$work/target" cargo check -q --offline) > "$work/log" 2>&1 || fail "cargo does not take the name"
verify $M --to rs --out "$work/rs" --crate-name my-Crate_2 || fail "verify refuses what gen wrote"
if verify $M --to rs --out "$work/rs"; then fail "verify without --crate-name accepts another name"; fi
grep -q "Cargo.toml isn't what was proved" "$work/log" || fail "verify does not say which file differs"
gen $M --to rs --out "$work/rs"; named "$work/rs" crate_name

# a crate of two modules keeps the name that it has, and --crate-name changes it
gen $M --to rs --out "$work/two"; gen $B --to rs --out "$work/two"; named "$work/two" crate_name
gen $B --to rs --out "$work/two" --crate-name both; named "$work/two" both
gen $M --to rs --out "$work/two"; named "$work/two" both

refused() { # <what it says> <gen's arguments>
  local said="$1" st=0; shift
  (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen $M "$@") > "$work/log" 2>&1 || st=$?
  [ $st = 2 ] || fail "$*: exit $st, not 2"
  grep -qF -- "$said" "$work/log" || fail "$*: it does not say: $said"
  [ ! -e "$work/no" ] || fail "$*: wrote files"
}
for n in 2fast _x -x "a b" a.b a/b né "" fn Self gen std num-bigint; do
  refused "a crate's name is of ASCII letters" --to rs --out "$work/no" --crate-name "$n"
done
refused "--crate-name is for Rust" --to ts --out "$work/no" --crate-name fine
refused "usage: leanto gen" --to rs --out "$work/no" --crate-name
refused "usage: leanto gen" --to rs --out "$work/no" --crate-name a --crate-name b
echo "crate name: Foo.Api gives foo, --crate-name overrides it, and what Cargo would not take is refused"
