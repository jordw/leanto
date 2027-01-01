#!/usr/bin/env bash
# Differential fuzz: random inputs (seeded) for the scalar/list
# exported functions of tests.fixtures.small.Fixtures.Pricing and Billing.Calendar;
# Lean's answers come from `leanto eval` (one call per function over
# the whole case list), generated code's answers from per-language
# drivers. A disagreement is a printer/runtime bug (the proofs cover
# translation to the core). Run in the dev image:
#   bin/dev bash tests/fuzz/run.sh [<scratch>]   (SEED/PER_FN envars)
# slow.yml's fuzz job runs it, by hand, before a release.
set -euo pipefail
cd "$(dirname "$0")/../.."
scratch="${1:-${TMPDIR:-/tmp}/leanto-fuzz}"
rm -rf "$scratch"; mkdir -p "$scratch"
seed="${SEED:-1}"; per_fn="${PER_FN:-40}"
py=$(command -v python3 || command -v python)

echo "== fuzz: generate Pricing + Billing in six languages"
# gen and eval read the fixture's .olean: build it first (a fresh
# checkout has none).
(cd dev && lake build -q leanto tests.fixtures.small.Fixtures.Pricing)
if [ -z "${FUZZ_GEN_SKIP:-}" ]; then
  (cd dev && lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Pricing \
    --to ts --out ../.lake/fuzz-gen/pricing/ts --to py --out ../.lake/fuzz-gen/pricing/py \
    --to rb --out ../.lake/fuzz-gen/pricing/rb --to go --out ../.lake/fuzz-gen/pricing/go \
    --to rs --out ../.lake/fuzz-gen/pricing/rs --to java --out ../.lake/fuzz-gen/pricing/java) > "$scratch/gen-pricing.log" 2>&1 \
    || { tail -n 20 "$scratch/gen-pricing.log"; exit 1; }
  (cd apps/billing && lake exe leanto gen Billing \
    --to ts --out ../../.lake/fuzz-gen/billing/ts --to py --out ../../.lake/fuzz-gen/billing/py \
    --to rb --out ../../.lake/fuzz-gen/billing/rb --to go --out ../../.lake/fuzz-gen/billing/go \
    --to rs --out ../../.lake/fuzz-gen/billing/rs --to java --out ../../.lake/fuzz-gen/billing/java) > "$scratch/gen-billing.log" 2>&1 \
    || { tail -n 20 "$scratch/gen-billing.log"; exit 1; }
fi

echo "== fuzz: $per_fn cases per function (seed $seed), Lean answers by leanto eval"
"$py" tests/fuzz/gen_cases.py "$seed" "$per_fn" "$scratch/cases.jsonl" "$scratch/exprs.json"
wantargs=""
for fn in basisPoints allocate instalments isLeap daysInMonth parseDigits; do
  mod=$("$py" -c "import json,sys; print(json.load(open('$scratch/exprs.json'))['$fn']['module'])")
  expr=$("$py" -c "import json,sys; print(json.load(open('$scratch/exprs.json'))['$fn']['expr'])")
  case "$mod" in
    tests.fixtures.small.*) (cd dev && lake exe leanto eval "$mod" "$expr") > "$scratch/want-$fn.json" ;;
    *) (cd apps/billing && lake exe leanto eval "$mod" "$expr") > "$scratch/want-$fn.json" ;;
  esac
  wantargs="$wantargs $fn=$scratch/want-$fn.json"
done
"$py" tests/fuzz/merge_wants.py "$scratch/cases.jsonl" "$scratch/cases_with_want.jsonl" $wantargs

gen=.lake/fuzz-gen
echo "== fuzz: TypeScript"
(cd .lake/fuzz-gen && printf '{"type":"module"}\n' > ts-package.json)
node tests/fuzz/driver.mts \
  "/work/$gen/pricing/ts/tests/fixtures/small/Fixtures/Pricing.ts" \
  "/work/$gen/billing/ts/Billing.ts" \
  "$scratch/cases_with_want.jsonl"
echo "== fuzz: Python"
"$py" tests/fuzz/driver.py \
  "/work/$gen/pricing/py" \
  "/work/$gen/billing/py" \
  "$scratch/cases_with_want.jsonl"
echo "== fuzz: Ruby"
ruby tests/fuzz/driver.rb \
  "$PWD/$gen/pricing/rb/tests/fixtures/small/fixtures/pricing.rb" \
  "$PWD/$gen/billing/rb/billing.rb" \
  "$scratch/cases_with_want.jsonl"
echo "== fuzz: Go (Pricing and Billing, separate binaries: both gens use module leanto.gen)"
mkdir -p "$gen/pricing/go/cmd/fuzz" "$gen/billing/go/cmd/fuzz"
cp tests/fuzz/go-pricing/main.go "$gen/pricing/go/cmd/fuzz/main.go"
cp tests/fuzz/go-billing/main.go "$gen/billing/go/cmd/fuzz/main.go"
case "$scratch" in /*) cases_abs="$scratch/cases_with_want.jsonl" ;; *) cases_abs="$PWD/$scratch/cases_with_want.jsonl" ;; esac
(cd "$gen/pricing/go" && go run ./cmd/fuzz "$cases_abs")
(cd "$gen/billing/go" && go run ./cmd/fuzz "$cases_abs")
echo "== fuzz: Rust"
rm -rf "$gen/rs-driver"; mkdir -p "$gen/rs-driver/src"
cp tests/fuzz/rs-driver/Cargo.toml "$gen/rs-driver/Cargo.toml"
cp tests/fuzz/rs-driver/src/main.rs "$gen/rs-driver/src/main.rs"
(cd "$gen/rs-driver" && cargo run -q -- "$cases_abs")
echo "== fuzz: Java"
"$py" tests/fuzz/to_tsv.py "$scratch/cases_with_want.jsonl" > "$scratch/cases.tsv"
mkdir -p "$scratch/java-classes"
# (what both folders have beside the runtime is the same, and is compiled once)
for f in "$gen"/billing/java/leanto/*.java; do
  cmp "$f" "$gen/pricing/java/leanto/${f##*/}"
done
javac -d "$scratch/java-classes" $(find "$gen/billing/java" "$gen/pricing/java" -name '*.java' ! -path '*/billing/java/leanto/*') tests/fuzz/Fuzz.java
java -cp "$scratch/java-classes" Fuzz "$scratch/cases.tsv"
echo "fuzz: all drivers agree with Lean (seed $seed, $per_fn per function)"
