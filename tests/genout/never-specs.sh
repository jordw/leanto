#!/usr/bin/env bash
# A spec that says what a function never gives counts for it; one that only assumes a function doesn't, and the schema and `leanto api` say so.
#   bash tests/genout/never-specs.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/never-specs"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$2"; exit 1; }
M=tests.fixtures.machine.NeverSpecs
dev_build $M
if leanto gen $M --to ts --out "$d/ts" --proofs $M --require-spec=all > "$d/log" 2>&1; then fail "cents, which a spec only assumes, needs none" "$d/log"; fi
grep -qE "NeverSpecs.Spec.assumesByOr, .*assumesCents, .*ofAny: only a hypothesis" "$d/log" || fail "it doesn't say why the spec of cents doesn't count" "$d/log"
! grep -qE "NeverSpecs.Spec.never(Both|ShipsFirst)" "$d/log" || fail "a spec of what never happens doesn't count" "$d/log"
leanto gen $M --to ts --out "$d/ts" --proofs $M --emit-schema "$d/s.json" > "$d/log" 2>&1 || fail "gen" "$d/log"
python - "$d/s.json" <<'PY'
import json, sys
fs = {f["lean"].split(".")[-1]: f for f in json.load(open(sys.argv[1]))["functions"]}
names = lambda f: [g["name"].split(".")[-1] for g in fs[f]["guarantees"]]
assert names("resume") == ["neverBoth"] and names("start") == ["neverShipsFirst"] and names("cents") == [], fs
assert set(s.split(".")[-1] for s in fs["cents"]["onlyAssumedBy"]) == {"assumesCents", "assumesByOr", "ofAny"}, fs["cents"]
assert "onlyAssumedBy" not in fs["resume"], fs["resume"]
PY
echo "genout never-specs: passed"
