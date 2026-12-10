# Lane apps: apps/billing and apps/refund, host-style projects: their proofs,
# generated code, vectors, hosts; refund also replays its hosts' recorded
# traces with `leanto replay`. Billing's conformance in Python, Java, Go and
# Rust (beside TypeScript and Ruby) is --full. Then the demo site, which
# compiles the generated TypeScript of the examples and of billing.
. tests/lanes/lib.sh
u=""; $update && u=--update
if $full; then step "apps/billing, all six languages (apps/billing/run.sh)"
else step "apps/billing, TypeScript and Ruby (apps/billing/run.sh; all six: --full)"; fi
if $full; then sh apps/billing/run.sh $u; else BILLING_LANGS="ts rb" sh apps/billing/run.sh $u; fi
step "apps/refund (a workflow with effects; leanto replay: apps/refund/run.sh)"
sh apps/refund/run.sh $u
step "apps/consent (agent consent workflow; leanto replay + leanto vectors: apps/consent/run.sh)"
sh apps/consent/run.sh $u
step "demo site (demo/build: the generated TS compiles into every page)"
# (demo/build runs on the host too, where Python is python3: the image has python)
mkdir -p "$S/bin"; command -v python3 > /dev/null || ln -sf "$(command -v python)" "$S/bin/python3"
PATH="$S/bin:$PATH" TSC=tsc demo/build "$S/site" > /dev/null
if grep -l -e '/\*SRC:' -e '<!--NAV-->' -e '/\*COMMON\*/' -e '/\*BUNDLE' "$S"/site/*.html; then
  echo "demo pages with unreplaced placeholders (above)" >&2; exit 1
fi
