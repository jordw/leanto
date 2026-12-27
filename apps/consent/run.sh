#!/bin/sh
# Everything a host repo's CI would check for the consent example, modelled
# on apps/refund/run.sh. Runs in the dev image, from the repo root:
#   bin/dev sh apps/consent/run.sh [--gen|--update]
# The Lean core is Examples.Consent (dev package), so builds run from dev/
# with the repo root as --root. gen/ and vectors/consent.json are generated,
# not committed; vectors/SHA256SUMS is. --update rewrites it; --gen stops
# after generating.
set -eu
cd "$(dirname "$0")/../.."
mode="${1:-}"
update=false
[ "$mode" = "--update" ] && update=true

echo "== consent: build the core and its proposed specs/proofs (dev/)"
(cd dev && lake build -q Examples.Consent proposals.Consent Proofs.Consent)
if [ "$mode" != "--gen" ]; then
echo "== consent: leanto check Specs proposals Proofs (the proposed specs)"
if out="$(cd dev && lake exe leanto --root .. check Specs proposals Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi
fi

echo "== consent: generate all six languages (apps/consent/gen)"
# one gen for the languages that share their proofs, Go and Rust beside it
# (apps/consent/parallel-gen.sh: the built binary, not lake exe, so the
# parallel step never races on dev/'s lake-manifest.json)
(cd dev && lake build -q leanto)
sh apps/consent/parallel-gen.sh

echo "== consent: vectors (Lean's own runs; vectors/SHA256SUMS)"
mkdir -p apps/consent/.lake
(cd dev && lake env lean --run ../apps/consent/vectors/Vectors.lean) > apps/consent/vectors/consent.json
[ "$mode" = "--gen" ] && exit 0
if $update; then (cd apps/consent/vectors && sha256sum consent.json > SHA256SUMS)
elif ! (cd apps/consent/vectors && sha256sum -c --quiet SHA256SUMS); then
  echo "consent: vectors/consent.json is not what vectors/SHA256SUMS says: Lean's results changed (run.sh --update rewrites it)" >&2; exit 1
fi

echo "== consent: TypeScript (tsc strict; conformance and the host)"
tsc -p apps/consent/tsconfig.json
node --test apps/consent/check/*.test.ts apps/consent/host/ts/*.test.ts

# The other five have no host here: only the conformance checks (check/).
cd apps/consent
echo "== consent: Ruby (ruby -wc; conformance)"
for f in $(find gen/rb -name "*.rb" | sort); do
  out="$(ruby -wc "$f" 2>&1 >/dev/null)"; if [ -n "$out" ]; then echo "$out"; exit 1; fi
done
ruby -w check/conformance_test.rb

echo "== consent: Python (pyright strict; conformance)"
pyright -p pyrightconfig.json > /dev/null
python -W error -m pytest -q -p no:cacheprovider

echo "== consent: Java (javac -Xlint:all -Werror; conformance)"
rm -rf .lake/consent-java
javac --release 21 -Xlint:all -Werror -encoding UTF-8 -d .lake/consent-java $(find gen/java check/java -name "*.java" | sort)
java -cp .lake/consent-java Conformance

echo "== consent: Go (gofmt, go vet; conformance)"
(cd check/go && test -z "$(gofmt -l .)" && go vet ./... && go test -count=1 ./...)

echo "== consent: Rust (cargo clippy -D warnings; conformance)"
(cd check/rs && CARGO_TARGET_DIR="$PWD/../../.lake/consent-rs-target" cargo clippy -q --locked --all-targets -- -D warnings \
  && CARGO_TARGET_DIR="$PWD/../../.lake/consent-rs-target" cargo test -q --locked)

echo "consent: all checks passed"
