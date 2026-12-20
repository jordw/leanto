#!/bin/sh
# The refund lane's parallel step: one gen for the languages that share
# their proofs, Go and Rust beside it. Called by run.sh (which has
# already run `lake build`) and by tests/apps/stale-manifest.sh.
#
# The gens are the built leanto binary, not `lake exe leanto`: concurrent
# lake invocations in one workspace race on lake-manifest.json (see
# apps/billing/parallel-gen.sh, which tells the whole story). The binary
# reads the manifest tolerantly and shares only the gen cache, whose
# writes are temp-file-plus-rename; LEAN_PATH/LEAN_SYSROOT are unset so
# the binary computes its search path from this workspace's manifest.
set -eu
cd "$(dirname "$0")"
root="$(cd ../.. && pwd)"
bin="$root/.lake/build/bin/leanto"
[ -x "$bin" ] || { echo "refund: $bin missing (run.sh builds leanto first)" >&2; exit 1; }

rm -rf gen
gen() { ../../bin/slot env -u LEAN_PATH -u LEAN_SYSROOT "$bin" gen Refund.Workflow "$@"; }
gen --to ts --out gen/ts --to rb --out gen/rb --to py --out gen/py/logic --to java --out gen/java > /dev/null & a=$!
gen --to go --out gen/go > /dev/null & b=$!
gen --to rs --out gen/rs > /dev/null & c=$!
st=0; wait $a || st=1; wait $b || st=1; wait $c || st=1
[ $st = 0 ] || { echo "refund: gen failed" >&2; exit 1; }
