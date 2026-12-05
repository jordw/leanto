#!/bin/sh
# Ruby-specific end-to-end checks (inside the dev image, from the repository
# root: bin/dev sh tests/rb/host/run.sh [--update]). tests/rb/host is a host
# Lean project (like tests/host) whose names collide with Ruby's. This
# builds it, generates Ruby for each library (snapshot: gen/), turns each
# expect/X.lean into a check script whose expected values Lean computes, and
# runs them; then the scripts in this directory that load several generated
# trees into one process.
set -eu
cd "$(dirname "$0")"
lake build -q 2>&1 | grep -v '^✔' || true
lake build -q > /dev/null
out=.lake/regen
rm -rf "$out"
lake exe leanto gen Shelf --to rb --out "$out/shelf" > /dev/null
lake exe leanto gen Other --to rb --out "$out/other" > /dev/null
# a root module named like a Ruby core module is refused, and generated
# under --rb-namespace
if lake exe leanto gen Comparable --to rb --out "$out/refused" > /dev/null 2> "$out/refused.txt"; then
  echo "leanto gen Comparable --to rb: not refused" >&2; exit 1
fi
grep -q "Ruby's own" "$out/refused.txt" || { cat "$out/refused.txt"; exit 1; }
rm -rf "$out/refused" "$out/refused.txt"
lake exe leanto gen Comparable --to rb --out "$out/comparable" --rb-namespace Shelfware::Gen > /dev/null
if [ "${1:-}" = "--update" ]; then
  rm -rf gen && mkdir gen && cp -r "$out"/* gen/
fi
diff -ru gen "$out"
for f in $(find gen -name "*.rb" | sort); do
  err="$(ruby -wc "$f" 2>&1 >/dev/null)"; if [ -n "$err" ]; then echo "$err"; exit 1; fi
done
for d in gen/*/; do rbs -I "$d/sig" validate > /dev/null; done
mkdir -p "$out/expect"
for f in expect/*.lean; do
  name="$(basename "$f" .lean | tr 'A-Z' 'a-z')"
  script="$out/expect/$name.rb"
  { echo '# frozen_string_literal: true'
    echo 'require_relative "../../../harness"'
    lake env lean "$f" | grep '^chk(\|^raises(\|^rb: ' | sed 's/^rb: //'; } > "$script"
  echo "== $f"
  ruby -w "$script"
done
for f in *_test.rb; do
  [ -e "$f" ] || continue
  echo "== $f"
  ruby -w "$f"
done
echo "tests/rb/host: build, gen rb, snapshot, checks ok"
