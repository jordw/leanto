#!/usr/bin/env bash
# A Java host of types made of themselves with a type parameter (RecursiveElements.lean): right values are answered as Lean answers
# (RecursiveElementsCheck/Answers.lean), and a key or an element that isn't of the type is refused when the host makes the value.
# Python and Ruby check the same in their constructors.
# Usage: RecursiveElements-check.sh <scratch dir>   (from tests/fixtures/small/fixtures.sh)
set -euo pipefail
mkdir -p "$1/recursive-elements"
work="$(cd "$1/recursive-elements" && pwd)"; rm -rf "${work:?}"/*
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
here="$root/tests/fixtures/small/Fixtures/RecursiveElementsCheck"
M=tests.fixtures.small.Fixtures.RecursiveElements
(cd "$root/dev" && lake build -q $M ${M}Check.Answers)
(cd "$root/dev" && lake env lean --run ../tests/fixtures/small/Fixtures/RecursiveElementsCheck/Answers.lean) > "$work/lean"
(cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen $M --to java --out "$work/java") > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
cp "$here/host/Main.java" "$work/java/"
(cd "$work/java" && javac --release 21 -Xlint:all -Werror -d ../classes $(find . -name "*.java") && java -cp ../classes Main) > "$work/java.out" 2>&1 ||
  { cat "$work/java.out"; exit 1; }
diff -u "$work/lean" "$work/java.out"
echo "recursive elements: Java answers as Lean does, and refuses what isn't of the type"
