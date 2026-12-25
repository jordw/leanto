#!/bin/bash
# The guide's and README's "Call the generated code": the programs run and print what Lean gives, each value of the table is
# one that the generated functions take for the Lean value beside it, and what README shows is in the guide's programs.
#   bash tests/genout/call-examples.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/call-examples"; rm -rf "$d"; mkdir -p "$d"
dev_build Examples.SplitBill tests.fixtures.machine.Shop
for m in Examples.SplitBill tests.fixtures.machine.Shop; do
  to=(); for l in ts py rb go java rs; do to+=(--to $l --out "$d/$m/$l/logic"); done
  leanto gen $m "${to[@]}" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
done
python tests/genout/call-examples.py "$d"
echo "genout call examples: passed"
