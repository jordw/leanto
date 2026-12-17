#!/bin/sh
# Everything a host repo's CI would check for the refund workflow. Runs in
# the dev image, from the repo root:
#   bin/dev sh apps/refund/run.sh [--gen|--update]
# (bin/test runs it). gen/ and vectors/refund.json are generated, not
# committed; vectors/SHA256SUMS and vectors/replay-patched.txt are, and
# --update rewrites them. --gen stops after generating.
set -eu
cd "$(dirname "$0")"
mode="${1:-}"
update=false
[ "$mode" = "--update" ] && update=true
same() { # same <committed> <fresh>: equal, or rewritten with --update
  if $update; then rm -rf "$1"; cp -r "$2" "$1"; else diff -ru "$1" "$2"; fi
}

echo "== refund: lake build (workflow, specs, proofs)"
lake build -q
if [ "$mode" != "--gen" ]; then
echo "== refund: leanto check Specs Proofs"
# (not `| tail`: sh has no pipefail, so the pipe would hide a failure)
if out="$(lake exe leanto check Specs Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi
fi

echo "== refund: generate TypeScript, Ruby, Python, Java, Go and Rust (gen/ts, gen/rb, gen/py/logic, gen/java, gen/go, gen/rs)"
rm -rf gen
# one gen for the languages that share their proofs, Go and Rust beside it
lake build -q leanto
../../bin/slot lake exe leanto gen Refund.Workflow --to ts --out gen/ts --to rb --out gen/rb --to py --out gen/py/logic --to java --out gen/java > /dev/null & a=$!
../../bin/slot lake exe leanto gen Refund.Workflow --to go --out gen/go > /dev/null & b=$!
../../bin/slot lake exe leanto gen Refund.Workflow --to rs --out gen/rs > /dev/null & c=$!
st=0; wait $a || st=1; wait $b || st=1; wait $c || st=1
[ $st = 0 ] || { echo "refund: gen failed" >&2; exit 1; }

echo "== refund: vectors (Lean's own runs; vectors/SHA256SUMS)"
lake env lean --run vectors/Vectors.lean > .lake/refund.json
mv .lake/refund.json vectors/refund.json
[ "$mode" = "--gen" ] && exit 0
if $update; then (cd vectors && sha256sum refund.json > SHA256SUMS)
elif ! (cd vectors && sha256sum -c --quiet SHA256SUMS); then
  echo "refund: vectors/refund.json is not what vectors/SHA256SUMS says: Lean's results changed (run.sh --update rewrites it)" >&2; exit 1
fi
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

# Java, Go and Rust record no traces of their own (no host here): their checks
# feed Lean's responses and compare every trace they write with Lean's text,
# byte for byte (check/java, check/go, check/rs).
echo "== refund: Java (javac -Xlint:all -Werror; conformance against Lean's traces)"
rm -rf .lake/refund-java
javac --release 21 -Xlint:all -Werror -encoding UTF-8 -d .lake/refund-java $(find gen/java check/java -name "*.java" | sort)
java -cp .lake/refund-java Conformance

echo "== refund: Go (gofmt, go vet; conformance against Lean's traces)"
(cd check/go && test -z "$(gofmt -l .)" && go vet ./... && go test -count=1 ./...)

echo "== refund: Rust (cargo clippy -D warnings; conformance against Lean's traces)"
(cd check/rs && CARGO_TARGET_DIR="$PWD/../../.lake/refund-rs-target" cargo clippy -q --locked --all-targets -- -D warnings \
  && CARGO_TARGET_DIR="$PWD/../../.lake/refund-rs-target" cargo test -q --locked)

echo "== refund: leanto replay of the hosts' traces"
lake exe leanto replay $(ls .lake/traces/*.json | grep -v patched.json)
# a host running hand-edited generated code: replay must find the step
status=0
lake exe leanto replay .lake/traces/patched.json > .lake/replay-patched.txt || status=$?
[ "$status" = 1 ] || { echo "replay of patched.json: exit $status, expected 1 (diverges)"; cat .lake/replay-patched.txt; exit 1; }
same vectors/replay-patched.txt .lake/replay-patched.txt

echo "refund: all checks passed"
