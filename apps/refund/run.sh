#!/bin/sh
# Everything a host repo's CI would check for the refund workflow. Runs in
# the dev image, from the repo root:
#   bin/dev sh apps/refund/run.sh [--update]
# (bin/test runs it). --update rewrites gen/, vectors/refund.json and
# vectors/replay-patched.txt.
set -eu
cd "$(dirname "$0")"
update=false
[ "${1:-}" = "--update" ] && update=true
same() { # same <committed> <fresh>: equal, or rewritten with --update
  if $update; then rm -rf "$1"; cp -r "$2" "$1"; else diff -ru "$1" "$2"; fi
}

echo "== refund: lake build (workflow, specs, proofs)"
lake build -q
echo "== refund: leanto check Specs Proofs"
# (not `| tail`: sh has no pipefail, so the pipe would hide a failure)
if out="$(lake exe leanto check Specs Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi

echo "== refund: committed generated code is current (gen/ts, gen/rb, gen/py/logic)"
rm -rf .lake/regen
lake exe leanto gen Refund --to ts --out .lake/regen/ts > /dev/null
lake exe leanto gen Refund --to rb --out .lake/regen/rb > /dev/null
lake exe leanto gen Refund --to py --out .lake/regen/py/logic > /dev/null
same gen/ts .lake/regen/ts
same gen/rb .lake/regen/rb
same gen/py .lake/regen/py

echo "== refund: vectors (Lean's own runs)"
lake env lean --run vectors/Vectors.lean > .lake/refund.json
same vectors/refund.json .lake/refund.json
echo "== refund: leanto replay agrees with every vector"
lake exe leanto replay vectors/refund.json > .lake/replay-vectors.txt
grep -c "agrees with the model" .lake/replay-vectors.txt

rm -rf .lake/traces
echo "== refund: TypeScript (tsc strict; conformance and the host, recording traces)"
tsc -p tsconfig.json
REFUND_TRACES=.lake/traces node --test check/*.test.ts host/ts/*.test.ts

echo "== refund: Ruby (ruby -wc; conformance and the host, recording traces)"
for f in $(find gen/rb -name "*.rb" | sort); do
  out="$(ruby -wc "$f" 2>&1 >/dev/null)"; if [ -n "$out" ]; then echo "$out"; exit 1; fi
done
REFUND_TRACES=.lake/traces ruby -w -e 'ARGV.each { |f| require File.expand_path(f) }' check/*_test.rb host/rb/*_test.rb

echo "== refund: Python (pyright strict; conformance and the host, recording traces)"
pyright -p pyrightconfig.json > /dev/null
REFUND_TRACES=.lake/traces python -W error -m pytest -q -p no:cacheprovider

echo "== refund: leanto replay of the hosts' traces"
lake exe leanto replay $(ls .lake/traces/*.json | grep -v patched.json)
# a host running hand-edited generated code: replay must find the step
status=0
lake exe leanto replay .lake/traces/patched.json > .lake/replay-patched.txt || status=$?
[ "$status" = 1 ] || { echo "replay of patched.json: exit $status, expected 1 (diverges)"; cat .lake/replay-patched.txt; exit 1; }
same vectors/replay-patched.txt .lake/replay-patched.txt

echo "refund: all checks passed"
