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
if [ "${1:-}" = "--update" ]; then
  rm -rf gen && mkdir gen && cp -r "$out"/* gen/
fi
diff -ru gen "$out"
for f in $(find gen -name "*.rb" | sort); do
  err="$(ruby -wc "$f" 2>&1 >/dev/null)"; if [ -n "$err" ]; then echo "$err"; exit 1; fi
done
mkdir -p "$out/expect"
for f in expect/*.lean; do
  name="$(basename "$f" .lean | tr 'A-Z' 'a-z')"
  script="$out/expect/$name.rb"
  { echo '# frozen_string_literal: true'
    echo 'require_relative "../../../harness"'
    echo 'Dir[File.join(__dir__, "../../../gen/shelf/**/*.rb")].sort.each { |f| require f }'
    lake env lean "$f" | grep '^chk(\|^raises(' ; } > "$script"
  echo "== $f"
  ruby -w "$script"
done
for f in *_test.rb; do
  [ -e "$f" ] || continue
  echo "== $f"
  ruby -w "$f"
done
echo "tests/rb/host: build, gen rb, snapshot, checks ok"
