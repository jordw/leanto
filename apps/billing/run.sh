#!/bin/sh
# Everything a host repo's CI would check for the billing app, plus
# conformance in all six languages. Runs in the dev image, from the repo root:
#   bin/dev sh apps/billing/run.sh [--gen|--update]
# (bin/test runs it). gen/ and vectors/billing.json are generated, not
# committed; vectors/SHA256SUMS is, so a change in Lean's own results (a
# toolchain bump) fails here: --update rewrites it. --gen stops after
# generating. BILLING_LANGS="ts rb" skips the Python, Java, Go and Rust
# conformance (bin/test does, except with --full).
set -eu
cd "$(dirname "$0")"
mode="${1:-}"
langs="${BILLING_LANGS:-ts rb py java go rs}"
on() { case " $langs " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }

echo "== billing: lake build (logic, specs, proofs)"
lake build -q
if [ "$mode" != "--gen" ]; then
echo "== billing: leanto check Specs Proofs"
# (not `| tail`: sh has no pipefail, so the pipe would hide a failure)
if out="$(lake exe leanto check Specs Proofs)"; then echo "$out" | tail -n 1
else echo "$out"; exit 1; fi

echo "== billing: the tested-only spec (vectors/Dates.lean)"
lake env lean --run vectors/Dates.lean
fi

# One gen per language, and Lean's vectors, side by side (bin/slot bounds how
# many gens run at once). TypeScript, Ruby, Python and Java could share one
# gen's core proof, but one after another in one process they were the
# lane's longest step; apart, each proves the core again, in parallel.
# --gen stops after TypeScript, Ruby and the vectors.
echo "== billing: generate TypeScript, Ruby$(on py && echo ', Python')$(on java && echo ', Java')$(on go && echo ', Go')$(on rs && echo ', Rust'), and Lean's vectors, side by side"
rm -rf gen .lake/conf check/rs/gen .lake/jobs; mkdir -p .lake/jobs
lake build -q leanto   # once, so the jobs below do not race to build it
# a job writes its status whatever happens (set -e would leave none on a failure)
job() { name=$1; shift; echo "$name" >> .lake/jobs/started
  (set +e; "$@" > ".lake/jobs/$name.log" 2>&1; echo $? > ".lake/jobs/$name.exit") & }
if [ "$mode" != "--gen" ]; then
  if on py; then job py ../../bin/slot lake exe leanto gen Billing --to py --out .lake/conf/pygen; fi
  if on java; then job java ../../bin/slot lake exe leanto gen Billing --to java --out .lake/conf/java; fi
  if on go; then job go ../../bin/slot lake exe leanto gen Billing --to go --out .lake/conf/go; fi
  if on rs; then job rs ../../bin/slot lake exe leanto gen Billing --to rs --out check/rs/gen; fi
fi
job ts ../../bin/slot lake exe leanto gen Billing --to ts --out gen/ts
job rb ../../bin/slot lake exe leanto gen Billing --to rb --out gen/rb
job vectors sh -c 'lake env lean --run vectors/Vectors.lean > .lake/billing.json'
wait
for n in $(cat .lake/jobs/started); do
  r=$(cat ".lake/jobs/$n.exit" 2>/dev/null || echo "no status")
  if [ "$r" != 0 ]; then echo "billing: $n failed ($r; 137 is killed, likely out of memory):" >&2; cat ".lake/jobs/$n.log" >&2; exit 1; fi
done

echo "== billing: vectors (Lean's own runs; vectors/SHA256SUMS)"
mv .lake/billing.json vectors/billing.json
[ "$mode" = "--gen" ] && exit 0
if [ "$mode" = "--update" ]; then (cd vectors && sha256sum billing.json > SHA256SUMS)
elif ! (cd vectors && sha256sum -c --quiet SHA256SUMS); then
  echo "billing: vectors/billing.json is not what vectors/SHA256SUMS says: Lean's results changed (run.sh --update rewrites it)" >&2; exit 1
fi

echo "== billing: TypeScript (tsc strict, schema check, conformance)"
tsc -p tsconfig.json
node host/ts/schema_check.ts
node --test check/*.test.ts host/ts/*.test.ts

echo "== billing: Ruby (ruby -wc, conformance)"
for f in $(find gen/rb -name "*.rb" | sort); do
  out="$(ruby -wc "$f" 2>&1 >/dev/null)"; if [ -n "$out" ]; then echo "$out"; exit 1; fi
done
ruby -w -e 'ARGV.each { |f| require File.expand_path(f) }' check/*_test.rb host/rb/*_test.rb

if on py; then
  echo "== billing: Python (pyright strict, conformance)"
  pyright -p check/pyrightconfig.json > /dev/null
  python -W error -m pytest -q -p no:cacheprovider check/test_conformance.py
fi

if on java; then
  echo "== billing: Java (javac -Xlint:all -Werror, conformance)"
  javac --release 21 -Xlint:all -Werror -encoding UTF-8 -d .lake/conf/jout \
    $(find .lake/conf/java -name "*.java" | sort) check/Conformance.java ../../Small/java/Json.java
  java -cp .lake/conf/jout Conformance vectors/billing.json
fi

if on go; then
  echo "== billing: Go (gofmt, go vet, staticcheck, conformance)"
  (cd .lake/conf/go && out="$(gofmt -l .)" && [ -z "$out" ] && go vet ./... && staticcheck -checks all ./...)
  (cd check/go && go test -count=1 ./...)
fi

if on rs; then
  echo "== billing: Rust (clippy -D warnings, conformance)"
  # check/rs/Cargo.lock's crates (serde_json, ...) into Cargo's registry: the
  # one networked step, so a clean machine (CI's empty registry) has them;
  # --locked fails if the lock no longer fits Cargo.toml or the generated crate
  (cd check/rs && cargo fetch -q --locked)
  (cd check/rs && CARGO_TARGET_DIR=/work/.lake/rs-target RUSTFLAGS="-D warnings" \
    cargo clippy -q --locked --offline -p billing -- -D warnings &&
    CARGO_TARGET_DIR=/work/.lake/rs-target cargo test -q --locked --offline)
fi

echo "billing: all checks passed"
