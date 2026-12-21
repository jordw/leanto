#!/usr/bin/env bash
# A cached gen prints the warnings the fresh gen printed: CodecClash's
# "no JSON functions ... already taken" appears on the first gen (fresh,
# empty cache) and again on the second (a cache hit).
set -euo pipefail
base="${1:?usage: bash tests/genout/cache-warnings.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/genout-cache-warnings"; rm -rf "$d"; mkdir -p "$d"
export LEANTO_GEN_CACHE_DIR="$d/cache"
(cd /work/dev && lake build -q tests.fixtures.small.Fixtures.CodecClash)
line='leanto: no JSON functions for Small.Fixtures.CodecClash.Trail Nat: encodeTrailOfNat already taken by Small.Fixtures.CodecClash.TrailOfNat'
for run in 1 2; do
  leanto gen tests.fixtures.small.Fixtures.CodecClash --to ts --out "$d/out$run" > "$d/gen$run.log" 2>&1 ||
    { echo "FAIL: gen $run"; cat "$d/gen$run.log"; exit 1; }
  grep -qF "$line" "$d/gen$run.log" || { echo "FAIL: gen $run does not say the codec name is taken"; cat "$d/gen$run.log"; exit 1; }
done
grep -q "proved before on these exact inputs" "$d/gen2.log" || { echo "FAIL: the second gen was not a cache hit"; cat "$d/gen2.log"; exit 1; }
! grep -q "proved before on these exact inputs" "$d/gen1.log" || { echo "FAIL: the first gen was a cache hit"; exit 1; }
echo "gen cache: a hit prints the fresh gen's warnings"
