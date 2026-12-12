#!/bin/bash
# What an explore record may claim (Fixtures/ContractExploreGuard.lean):
#   bash tests/contract/records-strict.sh <ct>   (from tests/lanes/build.sh, in /work)
# Fails if --record trusts the model's Hashable (a coarse one hides a
# violation from a fingerprinted search), if a function the model only uses
# in a guard is listed as explored, or if a record whose reachable property
# was not reached (the invariants hold vacuously) is used or passes --check.
set -euo pipefail
ct="${1:?usage: bash tests/contract/records-strict.sh <ct>}"
. tests/lanes/lib.sh
r="$ct/records-strict"; rm -rf "$r"; mkdir -p "$r/rec" "$r/vac"
FX=Fixtures.ContractExploreGuard
rec() { leanto --root .. explore "$@"; }
fail() { echo "records-strict: $*" >&2; exit 1; }
rec $FX guarded --record "$r/rec/guarded.json" > /dev/null
# exact states: the violation a fingerprinted search misses is found
if rec $FX coarse --record "$r/rec/coarse.json" > /dev/null; then
  fail "--record trusted the coarse Hashable: neverBadAtTwo held"; fi
python -I - "$r/rec/coarse.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
if d["exact"] is not True or [p["verdict"] for p in d["properties"]] != ["violated"]:
    sys.exit(f"records-strict: coarse: expected an exact run that finds the violation, got {d}")
PY
leanto --root .. contract $FX --proofs $FX --records "$r/rec" --md > "$r/with.md"
# one function's section, its heading line included, up to the next heading
section() { awk -v h="## \`$FX.$1\`" 'index($0, h) == 1 { p = 1; print; next } /^## / { p = 0 } p' "$r/with.md"; }
section guardStep | grep -q "explored within bounds: guarded atMostThree" || fail "guardStep is not explored"
if section guardFn | grep -q explored; then fail "guardFn, only the actions' condition, is listed as explored"; fi
if section coarseStep | grep -q explored; then fail "coarseStep is listed from a violated model"; fi
# vacuous: with --top 0 the counter never ticks, so reachesThree is not reached
if rec Fixtures.ContractExplore counter --top 0 --record "$r/vac/counter.json" > /dev/null; then
  fail "--record passed a run whose reachable property was not reached"; fi
leanto --root .. contract Fixtures.ContractExplore --proofs Fixtures.ContractExplore --records "$r/vac" --md \
  > "$r/vac.md" 2> "$r/vac.err"
if grep -q "explored within bounds" "$r/vac.md"; then fail "a vacuous record was used"; fi
grep -q "reachesThree was not reached" "$r/vac.err" || fail "the vacuous record was not reported: $(cat "$r/vac.err")"
if rec --check "$r/vac" > /dev/null 2>&1; then fail "--check passed a vacuous record"; fi
