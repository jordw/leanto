#!/usr/bin/env bash
# A fixture's host checks: six small hosts (<host dir>/main.ts main.py main.rb main.go
# Main.java host.rs) call the generated code of a fixture and print answers; they must equal
# what Lean prints for the same calls (an Answers.lean, run with `lean --run`).
#   bash tests/fixtures/small/Fixtures/host-run.sh <name> <Answers module> <host dir> <gen root> [prefix]
# <gen root>/<prefix>{ts,py,rb,go,java,rs} hold the fixture's generated trees (compiled by
# tests/fixtures/small/fixtures.sh before this runs). Expected values come from Lean, never from the hosts.
set -euo pipefail
name="${1:?usage: host-run.sh <name> <Answers module> <host dir> <gen root> [prefix]}"
answers="${2:?}"; host="${3:?}"; gen="${4:?}"; pre="${5:-}"
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
work="$(mktemp -d "${TMPDIR:-/tmp}/host-$name.XXXXXX")"
trap 'rm -rf "$work"' EXIT
fail() { echo "$name-host FAIL: $*" >&2; [ -f "$work/$1.log" ] && cat "$work/$1.log" >&2; exit 1; }
# (a command that hangs says which it is, and doesn't take the lane's whole time)
within() { local st=0; timeout 600 "$@" || st=$?; [ $st != 124 ] || echo "$name-host: stopped after 600s: $*" >&2; return $st; }
# tsc hung twice on 2026-12-27, before any generated code ran, and not in 600 tries to make it: stopped, it gets a second try. What it
# refuses, it refuses once.
again() { local st=0; timeout 120 "$@" || st=$?; [ $st = 124 ] || return $st; echo "$name-host: stopped after 120s, and tried again: $*" >&2; within "$@"; }
(cd "$root/dev" && within lake build -q "$answers") || fail answers
file="../$(echo "${answers//./\/}").lean"
(cd "$root/dev" && within lake env lean --run "$file") > "$work/expected" || fail answers
[ -s "$work/expected" ] || fail answers
check() { # <lang> <output file>
  if ! diff -u "$work/expected" "$2" > "$work/$1.diff" 2>&1; then
    echo "$name-host FAIL: $1 answers differ from Lean's:" >&2
    cat "$work/$1.diff" >&2
    exit 1
  fi
  echo "$name-host: $1 agrees with Lean"
}
cp "$host/main.ts" "$gen/${pre}ts/${name}_host.ts"
(cd "$gen/${pre}ts" && again tsc "${name}_host.ts" --outDir "$work/ts-out" --module nodenext --target es2022 --moduleResolution nodenext --rewriteRelativeImportExtensions --strict --skipLibCheck) > "$work/ts.log" 2>&1 || fail ts
within node "$work/ts-out/${name}_host.js" > "$work/ts.out" 2>> "$work/ts.log" || fail ts
check ts "$work/ts.out"
mkdir -p "$work/pyhost"
ln -s "$gen/${pre}py" "$work/pyhost/genpy"
cp "$host/main.py" "$gen/${pre}py/${name}_host.py"
(cd "$work/pyhost" && PYTHONPATH="$work/pyhost" timeout 120 python -m "genpy.${name}_host") > "$work/py.out" 2> "$work/py.log" || fail py
check py "$work/py.out"
(cd "$work/pyhost" && timeout 300 mypy --strict --no-incremental -m "genpy.${name}_host") > "$work/pymypy.log" 2>&1 || fail pymypy
cp "$host/main.rb" "$gen/${pre}rb/${name}_host.rb"
(cd "$gen/${pre}rb" && timeout 120 ruby "${name}_host.rb") > "$work/rb.out" 2> "$work/rb.log" || fail rb
check rb "$work/rb.out"
mkdir -p "$gen/${pre}go/host_$name"
cp "$host/main.go" "$gen/${pre}go/host_$name/main.go"
(cd "$gen/${pre}go" && timeout 600 go run "./host_$name") > "$work/go.out" 2> "$work/go.log" || fail go
check go "$work/go.out"
cp "$host/Main.java" "$gen/${pre}java/Main.java"
mkdir -p "$work/java-classes"
within javac --release 21 -d "$work/java-classes" $(find "$gen/${pre}java" -name "*.java") > "$work/java.log" 2>&1 || fail java
within java -cp "$work/java-classes" Main > "$work/java.out" 2>> "$work/java.log" || fail java
check java "$work/java.out"
mkdir -p "$gen/${pre}rs/examples"
cp "$host/host.rs" "$gen/${pre}rs/examples/${name}_host.rs"
(cd "$gen/${pre}rs" && CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$work/rs-target}" timeout 900 cargo run -q --example "${name}_host") > "$work/rs.out" 2> "$work/rs.log" || fail rs
check rs "$work/rs.out"
echo "$name-host: all six languages agree with Lean"
