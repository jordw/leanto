#!/usr/bin/env bash
# Models item 7 host checks: a host using A and B has one Decision type.
# Each language's host (tests/fixtures/small/Fixtures/Models/host/) builds a Decision from
# B's API, passes it into A's API (score/bumped) and B's (total), and prints
# the three answers; they must agree with Lean's (Models/Answers.lean).
#   bash tests/fixtures/small/Fixtures/Models/host-check.sh <models gen root>
# where the root holds ts/ py/ rb/ go/ java/ rs/ (B and A generated into
# each, B first). Runs after tests/fixtures/small/fixtures.sh has compiled the trees.
set -euo pipefail
gen="${1:?usage: host-check.sh <gen root> [prefix]}"
pre="${2:-}"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
host="$root/tests/fixtures/small/Fixtures/Models/host"
work="$(mktemp -d "${TMPDIR:-/tmp}/models-host.XXXXXX")"
trap 'rm -rf "$work"' EXIT
fail() { echo "models-host FAIL: $*" >&2; [ -f "$work/$1.log" ] && cat "$work/$1.log" >&2; exit 1; }
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.Answers) || fail answers
(cd "$root/dev" && lake env lean --run ../tests/fixtures/small/Fixtures/Models/Answers.lean) > "$work/expected" ||
  fail answers
check() { # <lang> <output file>
  if ! diff -u "$work/expected" "$2" > "$work/$1.diff" 2>&1; then
    echo "models-host FAIL: $1 answers differ from Lean's:" >&2
    cat "$work/$1.diff" >&2
    exit 1
  fi
  echo "models-host: $1 agrees with Lean"
}
# TypeScript: compile the host with the generated tree, then run it.
cp "$host/Main.ts" "$gen/${pre}ts/models_host.ts"
(cd "$gen/${pre}ts" && tsc models_host.ts --outDir "$work/ts-out" --module nodenext --target es2022 --moduleResolution nodenext --rewriteRelativeImportExtensions --strict --skipLibCheck) > "$work/ts.log" 2>&1 ||
  fail ts
node "$work/ts-out/models_host.js" > "$work/ts.out" 2>> "$work/ts.log" || fail ts
check ts "$work/ts.out"
# Python: the generated tree is run as one package (genpy), so the nested
# modules' relative rt import resolves.
mkdir -p "$work/pyhost"
ln -s "$gen/${pre}py" "$work/pyhost/genpy"
cp "$host/main.py" "$gen/${pre}py/models_host.py"
(cd "$work/pyhost" && PYTHONPATH="$work/pyhost" timeout 120 python -m genpy.models_host) > "$work/py.out" 2> "$work/py.log" ||
  fail py
check py "$work/py.out"
# Ruby
cp "$host/main.rb" "$gen/${pre}rb/models_host.rb"
(cd "$gen/${pre}rb" && timeout 120 ruby models_host.rb) > "$work/rb.out" 2> "$work/rb.log" || fail rb
check rb "$work/rb.out"
# Go
mkdir -p "$gen/${pre}go/host"
cp "$host/main.go" "$gen/${pre}go/host/main.go"
(cd "$gen/${pre}go" && timeout 600 go run ./host) > "$work/go.out" 2> "$work/go.log" || fail go
check go "$work/go.out"
# Java
cp "$host/Main.java" "$gen/${pre}java/Main.java"
mkdir -p "$work/java-classes"
javac --release 21 -d "$work/java-classes" $(find "$gen/${pre}java" -name "*.java") > "$work/java.log" 2>&1 || fail java
java -cp "$work/java-classes" Main > "$work/java.out" 2>> "$work/java.log" || fail java
check java "$work/java.out"
# Rust (an example of the generated crate)
mkdir -p "$gen/${pre}rs/examples"
cp "$host/host.rs" "$gen/${pre}rs/examples/models_host.rs"
(cd "$gen/${pre}rs" && CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$work/rs-target}" timeout 900 cargo run -q --example models_host) > "$work/rs.out" 2> "$work/rs.log" ||
  fail rs
check rs "$work/rs.out"
echo "models-host: all six languages agree with Lean (one Decision type)"
