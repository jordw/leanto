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
rm -rf apps/consent/gen
# one gen for the languages that share their proofs, Go and Rust beside it
(cd dev && lake build -q leanto)
g() { (cd dev && ../bin/slot lake exe leanto --root .. gen Examples.Consent "$@" > /dev/null); }
o=../apps/consent/gen
g --to ts --out $o/ts --to rb --out $o/rb --to py --out $o/py --to java --out $o/java & a=$!
g --to go --out $o/go & b=$!
g --to rs --out $o/rs & c=$!
st=0; wait $a || st=1; wait $b || st=1; wait $c || st=1
[ $st = 0 ] || { echo "consent: gen failed" >&2; exit 1; }

echo "== consent: vectors (Lean's own runs; vectors/SHA256SUMS)"
mkdir -p apps/consent/.lake
(cd dev && lake env lean --run ../apps/consent/vectors/Vectors.lean) > apps/consent/vectors/consent.json
[ "$mode" = "--gen" ] && exit 0
if $update; then (cd apps/consent/vectors && sha256sum consent.json > SHA256SUMS)
elif ! (cd apps/consent/vectors && sha256sum -c --quiet SHA256SUMS); then
  echo "consent: vectors/consent.json is not what vectors/SHA256SUMS says: Lean's results changed (run.sh --update rewrites it)" >&2; exit 1
fi
echo "== consent: leanto replay agrees with every vector"
(cd dev && lake exe leanto --root .. replay ../apps/consent/vectors/consent.json)

echo "== consent: TypeScript (tsc strict; conformance and the host, recording traces)"
tsc -p apps/consent/tsconfig.json
rm -rf apps/consent/.lake/traces
CONSENT_TRACES=$PWD/apps/consent/.lake/traces node --test apps/consent/check/*.test.ts apps/consent/host/ts/*.test.ts

echo "== consent: leanto replay of the hosts' traces"
(cd dev && lake exe leanto --root .. replay ../apps/consent/.lake/traces/*.json)

echo "consent: all checks passed"
