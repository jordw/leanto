#!/usr/bin/env bash
# Python, Ruby and Java hosts of a type made of itself whose parameter is used at two types (RecursiveTwoTypes.lean): right values are
# answered as Lean answers (RecursiveTwoTypesCheck/Answers.lean), and a function refuses a value whose key is of another type than its own.
# Usage: RecursiveTwoTypes-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
mkdir -p "$1/recursive-two-types"
work="$(cd "$1/recursive-two-types" && pwd)"; rm -rf "${work:?}"/*
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
here="$root/tests/fixtures/small/Fixtures/RecursiveTwoTypesCheck"
M=tests.fixtures.small.Fixtures.RecursiveTwoTypes
(cd "$root/dev" && lake build -q $M ${M}Check.Answers)
(cd "$root/dev" && lake env lean --run ../tests/fixtures/small/Fixtures/RecursiveTwoTypesCheck/Answers.lean) > "$work/lean"
for l in py rb java; do
  (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen $M --to $l --out "$work/$l") > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
done
cp "$here/host/main.py" "$work/py/"; cp "$here/host/main.rb" "$work/rb/"; cp "$here/host/Main.java" "$work/java/"
answers() { # <language> <command>
  bash -c "cd '$work/$1' && $2" > "$work/$1.out" 2>&1 || { cat "$work/$1.out"; exit 1; }
  diff -u "$work/lean" "$work/$1.out"
}
answers py "cd .. && python -m py.main"
answers rb "ruby main.rb"
answers java "javac --release 21 -Xlint:all -Werror -d ../classes \$(find . -name '*.java') && java -cp ../classes Main"
echo "a recursive type used at two types: Python, Ruby and Java answer as Lean does, and refuse a key that isn't of the function's type"
