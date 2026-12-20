#!/bin/sh
# The billing lane's parallel step: one gen per language, side by side
# under bin/slot. Called by run.sh (which has already run
# `lake build`, so the oleans and the leanto binary are current), and by
# tests/apps/stale-manifest.sh.
#
# The gens are the built leanto binary, not `lake exe leanto`: concurrent
# lake invocations in one workspace race on lake-manifest.json. When the
# manifest is stale (its lakefile newer than it, as on a fresh checkout or
# after CI extracts a build artifact over one), the first lakes rewrite
# it and another reading it mid-rewrite dies with
# "missing key: 'version'" -- the site-lane flake
# tests/site/stale-manifest.sh exercises for the dev workspace, and
# reproduced here with six parallel `lake exe leanto --version` in this
# directory. The binary reads the manifest tolerantly (Leanto.Host's
# packageDirs) and shares only the gen cache, whose writes are
# temp-file-plus-rename. LEAN_PATH/LEAN_SYSROOT are unset, as in
# tests/host/run.sh: the binary computes its own search path from the
# manifest, and a LEAN_PATH from an outer lake env would be this
# workspace's anyway only by accident.
set -eu
cd "$(dirname "$0")"
mode="${1:-}"
langs="${BILLING_LANGS:-ts rb py java go rs}"
on() { case " $langs " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
root="$(cd ../.. && pwd)"
bin="$root/.lake/build/bin/leanto"
[ -x "$bin" ] || { echo "billing: $bin missing (run.sh builds leanto first)" >&2; exit 1; }

rm -rf gen .lake/conf check/rs/gen .lake/jobs; mkdir -p .lake/jobs
# a job writes its status whatever happens (set -e would leave none on a failure)
job() { name=$1; shift; echo "$name" >> .lake/jobs/started
  (set +e; ../../bin/slot env -u LEAN_PATH -u LEAN_SYSROOT "$bin" gen Billing "$@" > ".lake/jobs/$name.log" 2>&1; echo $? > ".lake/jobs/$name.exit") & }
if [ "$mode" != "--gen" ]; then
  if on py; then job py --to py --out .lake/conf/pygen; fi
  if on java; then job java --to java --out .lake/conf/java; fi
  if on go; then job go --to go --out .lake/conf/go; fi
  if on rs; then job rs --to rs --out check/rs/gen; fi
fi
job ts --to ts --out gen/ts
job rb --to rb --out gen/rb
wait
for n in $(cat .lake/jobs/started); do
  r=$(cat ".lake/jobs/$n.exit" 2>/dev/null || echo "no status")
  if [ "$r" != 0 ]; then echo "billing: $n failed ($r; 137 is killed, likely out of memory):" >&2; cat ".lake/jobs/$n.log" >&2; exit 1; fi
done
