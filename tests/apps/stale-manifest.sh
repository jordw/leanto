#!/usr/bin/env bash
# Regression test for the parallel `lake exe` race on lake-manifest.json
# ("missing key: 'version'"): put each app workspace's manifest in the
# stale state a fresh checkout (or CI's artifact-over-checkout) has --
# lakefile newer than manifest -- and run the app's parallel gens.
# With `lake exe` processes the first lakes rewrite the manifest and
# another reading it mid-rewrite dies; reproduced in apps/billing with
# six parallel `lake exe leanto --version` (1 of 12 jobs failed).
# The apps' parallel-gen.sh scripts run the built leanto binary, which
# reads the manifest tolerantly and never writes it.
#
# usage: stale-manifest.sh billing|refund|consent
# Touching a lakefile must not happen while something else has lake
# processes in that workspace. Lane apps runs billing's under billing.lock,
# lane workflows, the only one that uses refund's, runs that, and the build
# lane, which runs alone before the others, runs consent's (dev/). The
# manifest is settled again at the end (one serial lake run). Billing and
# refund are built serially first (the build lane does not build the apps;
# their oleans are needed).
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"
check() { [ -s "$1" ] || { echo "stale-manifest: $1 missing or empty" >&2; exit 1; }; }

case "${1:-}" in
billing)
echo "== stale-manifest: apps/billing parallel gens"
# `lake build leanto` too: the parallel gens run that binary, and it must
# be built from the same sources as the oleans it checks proofs against
# (a stale binary fails every kernel check: unknown constant).
(cd apps/billing && lake build -q && lake build -q leanto)
touch apps/billing/lakefile.toml
sh apps/billing/parallel-gen.sh
check apps/billing/gen/ts/Billing.ts
check apps/billing/gen/rb/billing.rb
check apps/billing/.lake/conf/pygen/billing.py
check apps/billing/check/rs/gen/src/billing.rs
(cd apps/billing && lake exe leanto --version > /dev/null)
;;
refund)
echo "== stale-manifest: apps/refund parallel gens"
(cd apps/refund && lake build -q && lake build -q leanto)
touch apps/refund/lakefile.toml
sh apps/refund/parallel-gen.sh
check apps/refund/gen/ts/Refund/Workflow.ts
check apps/refund/gen/rb/refund/workflow.rb
check apps/refund/gen/go/go.mod
check apps/refund/gen/rs/Cargo.toml
(cd apps/refund && lake exe leanto --version > /dev/null)
;;
consent)
echo "== stale-manifest: apps/consent parallel gens (dev workspace)"
(cd dev && lake build -q leanto)
touch dev/lakefile.toml
sh apps/consent/parallel-gen.sh
check apps/consent/gen/ts/Examples/Consent.ts
check apps/consent/gen/rb/examples/consent.rb
check apps/consent/gen/go/go.mod
check apps/consent/gen/rs/Cargo.toml
(cd dev && lake exe leanto --version > /dev/null)
;;
*) echo "usage: stale-manifest.sh billing|refund|consent" >&2; exit 2 ;;
esac

echo "$1: parallel gens ok under a stale manifest"
