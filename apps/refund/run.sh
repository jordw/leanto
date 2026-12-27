#!/bin/sh
# Everything a host repo's CI would check for the refund workflow. Runs in
# the dev image, from the repo root:
#   bin/dev sh apps/refund/run.sh [--gen|--update]
# (bin/test runs it). gen/ and vectors/refund.json are generated, not
# committed; vectors/SHA256SUMS is, and --update rewrites it. --gen stops after generating.
set -eu
cd "$(dirname "$0")"
mode="${1:-}"
update=false
[ "$mode" = "--update" ] && update=true

echo "== refund: lake build (workflow, specs, proofs)"
lake build -q
if [ "$mode" != "--gen" ]; then
echo "== refund: leanto check Specs proposals Proofs"
# (not `| tail`: sh has no pipefail, so the pipe would hide a failure)
if out="$(lake exe leanto check Specs proposals Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi
fi

echo "== refund: generate TypeScript, Ruby, Python, Java, Go and Rust (gen/ts, gen/rb, gen/py/logic, gen/java, gen/go, gen/rs)"
# one gen for the languages that share their proofs, Go and Rust beside it
# (apps/refund/parallel-gen.sh: the built binary, not lake exe, so the
# parallel step never races on lake-manifest.json)
lake build -q leanto
sh parallel-gen.sh

echo "== refund: vectors (Lean's own runs; vectors/SHA256SUMS)"
lake env lean --run vectors/Vectors.lean > .lake/refund.json
mv .lake/refund.json vectors/refund.json
[ "$mode" = "--gen" ] && exit 0
if $update; then (cd vectors && sha256sum refund.json > SHA256SUMS)
elif ! (cd vectors && sha256sum -c --quiet SHA256SUMS); then
  echo "refund: vectors/refund.json is not what vectors/SHA256SUMS says: Lean's results changed (run.sh --update rewrites it)" >&2; exit 1
fi

echo "== refund: TypeScript (tsc strict; conformance and the host)"
tsc -p tsconfig.json
node --test check/*.test.ts host/ts/*.test.ts

echo "== refund: Ruby (ruby -wc; conformance and the host)"
for f in $(find gen/rb -name "*.rb" | sort); do
  out="$(ruby -wc "$f" 2>&1 >/dev/null)"; if [ -n "$out" ]; then echo "$out"; exit 1; fi
done
ruby -w -e 'ARGV.each { |f| require File.expand_path(f) }' check/*_test.rb host/rb/*_test.rb

echo "== refund: Python (pyright strict; conformance and the host)"
pyright -p pyrightconfig.json > /dev/null
python -W error -m pytest -q -p no:cacheprovider

echo "== refund: Java (javac -Xlint:all -Werror; conformance and the host)"
rm -rf .lake/refund-java
javac --release 21 -Xlint:all -Werror -encoding UTF-8 -d .lake/refund-java $(find gen/java check/java host/java -name "*.java" | sort)
java -cp .lake/refund-java Conformance
java -cp .lake/refund-java RefundsTest

echo "== refund: Go (gofmt, go vet; conformance and the host)"
for d in check/go host/go; do (cd $d && test -z "$(gofmt -l .)" && go vet ./... && go test -count=1 ./...); done

echo "== refund: Rust (cargo clippy -D warnings; conformance and the host)"
for d in check/rs host/rs; do
  (cd $d && CARGO_TARGET_DIR="$PWD/../../.lake/refund-rs-target" cargo clippy -q --locked --all-targets -- -D warnings \
    && CARGO_TARGET_DIR="$PWD/../../.lake/refund-rs-target" cargo test -q --locked)
done

echo "refund: all checks passed"
