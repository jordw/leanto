#!/usr/bin/env bash
# A host that returns a value of the wrong type from a callback (a negative Nat, a number for a string, a
# truthy non-Bool, a lone surrogate, invalid UTF-8) must make the generated code stop with an error, not
# answer. Each line a host prints is `ok ...` (it stopped) or `WRONG ...` (it returned); any WRONG fails.
# Rust has no such host: its types hold only their own values.
#   bash tests/fixtures/small/Fixtures/CallbacksReprBadHost/run.sh <gen root> [prefix]
# <gen root>/<prefix>{ts,py,rb,go,java} hold the generated CallbacksRepr fixture (tests/fixtures/small/fixtures.sh makes them).
set -euo pipefail
gen="${1:?usage: run.sh <gen root> [prefix]}"; pre="${2:-}"
h="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d "${TMPDIR:-/tmp}/cbbad.XXXXXX")"; trap 'rm -rf "$work"' EXIT
fail() { echo "callbacks-repr-bad-host FAIL: $*" >&2; [ -f "$work/$1.log" ] && cat "$work/$1.log" >&2; exit 1; }
check() { # <lang> <output file>
  if grep -q '^WRONG' "$2" || ! grep -q '^ok' "$2"; then echo "callbacks-repr-bad-host FAIL: $1" >&2; cat "$2" >&2; exit 1; fi
  echo "callbacks-repr-bad-host: $1 stops on every bad value ($(grep -c '^ok' "$2"))"
}
cp "$h/main.ts" "$gen/${pre}ts/bad_host.ts"
(cd "$gen/${pre}ts" && tsc bad_host.ts --outDir "$work/ts-out" --module nodenext --target es2022 --moduleResolution nodenext --rewriteRelativeImportExtensions --strict --skipLibCheck) > "$work/ts.log" 2>&1 || fail ts
node "$work/ts-out/bad_host.js" > "$work/ts.out" 2>> "$work/ts.log" || fail ts
check ts "$work/ts.out"
mkdir -p "$work/pyhost"; ln -s "$gen/${pre}py" "$work/pyhost/genpy"
cp "$h/main.py" "$gen/${pre}py/bad_host.py"
(cd "$work/pyhost" && PYTHONPATH="$work/pyhost" timeout 120 python -m genpy.bad_host) > "$work/py.out" 2> "$work/py.log" || fail py
check py "$work/py.out"
cp "$h/main.rb" "$gen/${pre}rb/bad_host.rb"
(cd "$gen/${pre}rb" && timeout 120 ruby bad_host.rb) > "$work/rb.out" 2> "$work/rb.log" || fail rb
check rb "$work/rb.out"
mkdir -p "$gen/${pre}go/host_bad"; cp "$h/main.go" "$gen/${pre}go/host_bad/main.go"
(cd "$gen/${pre}go" && timeout 600 go run ./host_bad) > "$work/go.out" 2> "$work/go.log" || fail go
check go "$work/go.out"
mkdir -p "$work/badjava"; cp "$h/Main.java" "$work/badjava/Main.java"; mkdir -p "$work/java-classes"
javac --release 21 -d "$work/java-classes" $(find "$gen/${pre}java" -name "*.java" ! -path "$gen/${pre}java/Main.java") "$work/badjava/Main.java" > "$work/java.log" 2>&1 || fail java
java -cp "$work/java-classes" Main > "$work/java.out" 2>> "$work/java.log" || fail java
check java "$work/java.out"
