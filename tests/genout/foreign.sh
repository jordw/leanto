#!/bin/bash
# A user's own file at a generated path in a subdirectory of --out, and the
# refusal it gets (Leanto/Cli/Main.lean, writeOut; Leanto/Cli/Gen/Files.lean):
#   bash tests/genout/foreign.sh <scratch>      (from tests/lanes/checks.sh)
# tests.fixtures.machine.ContractPositionsLib generates
# tests/fixtures/machine/contract_positions_lib.py (and rt.py) into --out. Placing your
# own file at that generated path, with no .leanto-files listing it, must
# stop the run before anything is written, naming the path; a file at a
# path gen does not write is left alone; a byte-identical file is accepted.
set -euo pipefail
base="${1:?usage: bash tests/genout/foreign.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/genout-foreign"; rm -rf "$d"; mkdir -p "$d"
B=tests.fixtures.machine.ContractPositionsLib
K=tests/fixtures/machine/contract_positions_lib.py
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }
gen() { leanto gen "$1" --to py --out "$2" > "$d/log" 2>&1; }

# 1. your file at a generated subdirectory path, no manifest: refused by
#    name, file intact, nothing else written, no uncaught exception
o="$d/user"; mkdir -p "$o/tests/fixtures/machine"; echo "# mine" > "$o/$K"
if gen $B "$o"; then bad "subdir user file: gen exited 0"
elif ! grep -q "$o/$K" "$d/log"; then bad "subdir user file: the error does not name $K"; cat "$d/log"
elif grep -q "uncaught exception" "$d/log"; then bad "subdir user file: refusal is an uncaught exception"; cat "$d/log"
elif [ "$(cat "$o/$K")" != "# mine" ]; then bad "subdir user file: $K was overwritten"
elif [ "$(find "$o" -type f | wc -l)" -ne 1 ]; then bad "subdir user file: other files were written"
else ok "a user's file at a generated subdirectory path is refused by name, nothing written"; fi

# 2. your file at a path this gen does not write: left alone, gen succeeds
o2="$d/other"; mkdir -p "$o2/tests/fixtures/machine"; echo "# mine" > "$o2/tests/fixtures/machine/contract_kits.py"
if gen $B "$o2" && [ "$(cat "$o2/tests/fixtures/machine/contract_kits.py")" = "# mine" ] \
   && [ -f "$o2/$K" ]; then
  ok "a user's file at a path gen does not write is left alone"
else bad "non-target user file: gen failed or the file changed"; cat "$d/log"; fi

# 3. a byte-identical file at a generated path, manifest removed: accepted
o3="$d/same"; gen $B "$o3"; rm "$o3/.leanto-files"
if gen $B "$o3" && [ -f "$o3/.leanto-files" ]; then
  ok "a byte-identical file not in the manifest is accepted"
else bad "identical file: refused"; cat "$d/log"; fi

[ $fail -eq 0 ] && echo "genout foreign: all cases passed" || { echo "genout foreign: FAILED"; exit 1; }
