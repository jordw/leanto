#!/bin/sh
# Build the probes (Lean prints each module's expected report with #eval)
# and generate Python into audit/py/gen. Run inside the dev image:
#   bin/dev sh audit/py/probe/run.sh
set -eu
cd "$(dirname "$0")"
lake build 2>&1 | sed -n -e 's/^info: Probe\/\([A-Za-z]*\)\.lean:[0-9:]*/== \1/p;t' -e '/^Build completed/d' -e '/^[^✔⚠ℹ✖]/p' > .lake/build.log || true
lake build -q >/dev/null
rm -rf ../gen && lake exe leanto gen Probe --to py --out ../gen >/dev/null
