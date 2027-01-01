#!/bin/bash
# Names that a language can't have, or has for something else, are refused with the reason, and nothing is written: modules whose file is
# one of leanto's or of the language's own, options that are no names, and functions and fields that would be told apart by their order.
#   bash tests/genout/taken-names.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/taken-names"; rm -rf "$d"; mkdir -p "$d/p/Bin"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
F=tests.fixtures.machine
# no <what it says> <gen's arguments>
no() {
  local say=$1; shift
  if "$@" --out "$d/out" > "$d/log" 2>&1; then fail "$*: taken"; fi
  grep -qF -- "$say" "$d/log" || fail "$*: it doesn't say: $say"
  [ -z "$(find "$d/out" -type f 2>/dev/null)" ] || fail "$*: files were written"
}
dev_build $F.NoLetters $F.SameLetters $F.Shop
for l in ts go py rb java rs; do
  no "α: no letter or digit of its name" leanto gen $F.NoLetters --to $l
  no "are both called" leanto gen $F.SameLetters --to $l
done
no "the Ruby module Data would have the name of a class of Ruby's own" leanto gen $F.Shop --to rb --rb-namespace Data
no "a Ruby module's name is of constants" leanto gen $F.Shop --to rb --rb-namespace my-app
no "a Java package's name is of names between single dots" leanto gen $F.Shop --to java --package com.class.x
no "a Go module's path" leanto gen $F.Shop --to go --module "my module"

cat > "$d/p/lakefile.toml" <<'T'
name = "p"
[[require]]
name = "leanto"
path = "/work"
[[lean_lib]]
name = "P"
srcDir = "."
globs = ["Rt", "Main", "Data", "Num", "Lib", "Math", "PayError", "Clash", "Bin.+"]
T
cp lean-toolchain "$d/p/"
for m in Rt Main Data Num Lib Math PayError Bin/Tool; do printf 'import Leanto\n@[leanto] def %sTwice (n : Nat) : Nat := n + n\n' "$(basename $m | tr A-Z a-z)" > "$d/p/$m.lean"; done
cat > "$d/p/Clash.lean" <<'L'
import Leanto
namespace Clash
inductive Except where
  | bad
  | fine (n : Nat)
@[leanto] def both (a : Clash.Except) (b : _root_.Except String Nat) : Nat := match a, b with | .fine n, .ok m => n + m | _, _ => 0
end Clash
L
in_p() { (cd "$d/p" && lake exe leanto "$@"); }
(cd "$d/p" && lake build -q P)
no "which is a file of leanto's own there" in_p gen Rt --to ts
no "which is a file of leanto's own there" in_p gen Num --to rs
no "which is a file of leanto's own there" in_p gen Lib --to rs
no "which is leanto's own: rename the module" in_p gen Rt --to go
no "have the name of a class of leanto's own" in_p gen Rt --to rb
no "have the name of a class of Ruby's own" in_p gen Data --to rb
no "the Ruby module Math would have the name of a module of Ruby's own" in_p gen Math --to rb
for l in ts go py rb java rs; do no "as Lean's own \`Except\` is, which the program has too; rename it" in_p gen Clash --to $l; done
no "src/main.rs, which cargo takes for a program" in_p gen Main --to rs
no "src/bin, where cargo looks for programs" in_p gen Bin.Tool --to rs
in_p gen Data --to rb --rb-namespace Mine --out "$d/ok" > "$d/log" 2>&1 || fail "Data in a module of the user's"
# (an error's name that isn't Ruby's is the user's to take)
in_p gen PayError --to rb --out "$d/error" > "$d/log" 2>&1 || fail "PayError in Ruby"
echo "genout taken names: passed"
