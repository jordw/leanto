#!/usr/bin/env bash
# `leanto verify --independent` where elan has no default toolchain, and none is named by the environment: as init's bootstrap leaves it.
#   bash tests/genout/no-default-toolchain.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/no-default-toolchain"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.small.Fixtures.Models.B.Api
if (cd / && env -u ELAN_TOOLCHAIN lean --version) > "$d/default.log" 2>&1; then echo "FAIL: elan has a default toolchain here, so this shows nothing"; exit 1; fi
# (not by `lake exe`, which names the toolchain to what it runs)
run() { (cd dev && lake env env -u ELAN_TOOLCHAIN -u LEANTO_KERNEL ../.lake/build/bin/leanto --root .. "$@"); }
(cd dev && LEANTO_GEN_CACHE=0 lake exe leanto --root .. gen $M --to py --out "$d/out") > "$d/gen.log" 2>&1 || { cat "$d/gen.log"; exit 1; }
run verify $M --to py --out "$d/out" --independent > "$d/verify.log" 2>&1 || { tail -5 "$d/verify.log"; echo "FAIL: verify --independent"; exit 1; }
grep -q "con-ron and nanoda.* accept" "$d/verify.log" || { cat "$d/verify.log"; echo "FAIL: it doesn't say who checked"; exit 1; }
echo "genout no default toolchain: passed"
