#!/bin/bash
# The contract block's five-line cap (Fixtures/ContractCap.lean): the lines
# left out are the weakest, and the last line says what they are, so five
# proved lines cannot hide a tested-only one behind "and 1 more":
#   bash tests/contract/cap.sh <ct>      (from tests/lanes/build.sh, in /work)
set -euo pipefail
ct="${1:?usage: bash tests/contract/cap.sh <ct>}"
. tests/lanes/lib.sh
d="$ct/cap"; rm -rf "$d"; mkdir -p "$d"
FX=Fixtures.ContractCap
leanto --root .. gen $FX --to py --out "$d/py" --proofs $FX > /dev/null
want='and 1 more: 1 tested only (`leanto contract`)'
f="$d/py/fixtures/contract_cap.py"
if grep -qF "$want" "$f"; then echo "ok: the cap line names the tested-only spec it leaves out"
else echo "FAIL: $f has no line '$want':"; sed -n '/Contract:/,/translation:/p' "$f"; exit 1; fi
