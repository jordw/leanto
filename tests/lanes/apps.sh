# Lane apps: apps/billing and apps/refund, host-style projects: their proofs,
# generated code, vectors, hosts; refund also replays its hosts' recorded
# traces with `leanto replay`. Billing's conformance in Python, Java, Go and
# Rust (beside TypeScript and Ruby) is --full.
. tests/lanes/lib.sh
u=""; $update && u=--update
if $full; then step "apps/billing, all six languages (apps/billing/run.sh)"
else step "apps/billing, TypeScript and Ruby (apps/billing/run.sh; all six: --full)"; fi
if $full; then sh apps/billing/run.sh $u; else BILLING_LANGS="ts rb" sh apps/billing/run.sh $u; fi
step "apps/refund (a workflow with effects; leanto replay: apps/refund/run.sh)"
sh apps/refund/run.sh $u
