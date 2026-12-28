#!/usr/bin/env bash
# A machine whose state and input types are written as an `abbrev` is checked as one with the types written out.
#   bash tests/machine/abbrev-state.sh   (lane machines)
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-abbrev.XXXXXX)"; trap 'rm -rf "$d"' EXIT
dev_build tests.fixtures.machine.AbbrevState
leanto --root .. check tests.fixtures.machine.AbbrevState > "$d/log" 2>&1 || { cat "$d/log"; echo "FAIL: refused"; exit 1; }
grep -q "AbbrevState.counter: OK" "$d/log" || { cat "$d/log"; echo "FAIL: not checked"; exit 1; }
echo "machine abbrev-state: passed"
