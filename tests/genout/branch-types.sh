#!/usr/bin/env bash
# One name for variables of several types, in branches of their own: mypy and pyright take the Python, each language's compiler the rest, and Python
# says what Lean says.
#   bash tests/genout/branch-types.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/branch-types"; rm -rf "$d"; mkdir -p "$d"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
M=tests.fixtures.machine.BranchTypes
dev_build $M
for l in ts py rb go java rs; do leanto gen $M --to $l --out "$d/$l" --compile > "$d/log" 2>&1 || fail "gen $l"; done
(cd "$d/py" && mypy --strict . && pyright .) > "$d/log" 2>&1 || fail "mypy and pyright"
printf 'import %s\n#eval IO.println Fixtures.BranchTypes.report\n' $M > "$d/Answers.lean"
(cd dev && lake env lean "$d/Answers.lean") > "$d/lean.txt"
(cd "$d" && python -c 'from py.tests.fixtures.machine.branch_types import report; print(report() if callable(report) else report)') > "$d/py.txt"
cmp "$d/lean.txt" "$d/py.txt" || fail "Python says something else"
echo "genout branch-types: passed"
