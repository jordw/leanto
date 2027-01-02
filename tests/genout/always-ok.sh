#!/bin/bash
# An `Except` that is always `ok`: each language's compiler takes it. (Not among the fixtures, since pyright, other than mypy, takes the variable
# for an `ExceptOk` from there on, and finds wrong types in the branch of the error, which is never run.)
#   bash tests/genout/always-ok.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/always-ok"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.AlwaysOk
dev_build $M
leanto gen $M $(for l in ts py rb go java rs; do printf -- '--to %s --out %s/%s ' $l "$d" $l; done) --compile > "$d/log" 2>&1 || { echo "FAIL: gen"; cat "$d/log"; exit 1; }
echo "genout always-ok: passed"
