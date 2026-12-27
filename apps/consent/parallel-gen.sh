#!/bin/sh
# The consent lane's parallel step: one gen for the languages that share
# their proofs, Go and Rust beside it. Called by run.sh (which has
# already built the core and leanto in dev/) and by
# tests/apps/stale-manifest.sh.
#
# The gens are the built leanto binary, not `lake exe leanto`: concurrent
# lake invocations in the dev workspace race on its lake-manifest.json
# (see apps/billing/parallel-gen.sh). The binary reads the manifest
# tolerantly and shares only the gen cache, whose writes are
# temp-file-plus-rename; LEAN_PATH/LEAN_SYSROOT are unset so the binary
# computes its search path from dev/'s manifest. That also drops the old
# `--root ..`: with root at the repository root the binary missed dev/'s
# build output, which lake used to supply through LEAN_PATH; from dev/
# (as the site lane's parallel gens run) the search path is dev/'s own,
# and the generated tree is byte-identical (checked against the
# `lake exe leanto --root ..` output).
set -eu
cd "$(dirname "$0")/../.."
root="$PWD"
bin="$root/.lake/build/bin/leanto"
[ -x "$bin" ] || { echo "consent: $bin missing (run.sh builds leanto first)" >&2; exit 1; }

rm -rf apps/consent/gen
g() { (cd dev && ../bin/slot env -u LEAN_PATH -u LEAN_SYSROOT "$bin" gen Examples.Consent "$@" > /dev/null); }
o=../apps/consent/gen
g --to ts --out $o/ts --to rb --out $o/rb --to py --out $o/py/logic --to java --out $o/java & a=$!
g --to go --out $o/go & b=$!
g --to rs --out $o/rs & c=$!
st=0; wait $a || st=1; wait $b || st=1; wait $c || st=1
[ $st = 0 ] || { echo "consent: gen failed" >&2; exit 1; }
