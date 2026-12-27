#!/bin/bash
# What `leanto api --lang` says to import where leanto.toml puts the code outside of the Lean project: paths from the folder that the user
# is in, and Python's package from the project that it is in. The Python and TypeScript lines are run, against the code that gen writes there.
# And lint's note on recursion: which exported function gets to it.
#   bash tests/genout/api-paths.sh <scratch>   (lane genout)
set -euo pipefail
root=$(pwd)
h="$1/api-paths"; rm -rf "$h"; mkdir -p "$h/logic/Shop" "$h/web/src" "$h/service/src/acme"
fail() { echo "FAIL: $1"; shift; cat "$@"; exit 1; }
cp lean-toolchain "$h/logic/"; cp lean-toolchain "$h/"
printf 'name = "logic"\n[[require]]\nname = "leanto"\npath = "%s"\n[[lean_lib]]\nname = "Shop"\nglobs = ["Shop.+"]\n' "$root" > "$h/logic/lakefile.toml"
printf '[out]\nts = "../web/src/generated"\npy = "../service/src/acme/logic"\nrb = "../app/lib/rules"\n[defaults]\ntargets = ["ts", "py", "rb"]\n' > "$h/logic/leanto.toml"
printf '[project]\nname = "acme"\n' > "$h/service/pyproject.toml"; touch "$h/service/src/acme/__init__.py"
cat > "$h/logic/Shop/Api.lean" <<'L'
import Leanto
namespace Shop
inductive Box where
  | empty
  | holds (left right : Box)
def depth : Box → Nat
  | .empty => 0
  | .holds l r => 1 + max (depth l) (depth r)
def tooDeep (b : Box) : Bool := depth b > 3
@[leanto] def fits (b : Box) : Bool := !tooDeep b
@[leanto] def flat (b : Box) : Bool := depth b < 2
end Shop
L
cd "$h/logic"
unset LEAN_PATH LEAN_SYSROOT
api() { lake -q exe leanto api --lang "$1" Shop > "$h/$1.txt" 2> "$h/err" || fail "api $1" "$h/err"; }
has() { grep -qxF -- "$2" "$h/$1.txt" || fail "api $1 doesn't say: $2" "$h/$1.txt"; }
api ts; api py; api rb
has ts 'import { fits, flat, type Box } from "../web/src/generated/Shop/Api.ts";'
has py 'from acme.logic.shop.api import BoxEmpty, BoxHolds, Box, fits, flat'
has rb 'require_relative "../app/lib/rules/shop/api"'
grep -qF "$h" "$h"/*.txt && fail "api says an absolute path" "$h"/*.txt
# from the host's folder
(cd "$h" && lake -q -d logic exe leanto --root logic api --lang ts Shop > "$h/top.txt")
grep -qF 'from "./web/src/generated/Shop/Api.ts";' "$h/top.txt" || fail "api from the host's folder" "$h/top.txt"
lake -q exe leanto gen Shop.Api --to ts --out ../web/src/generated --to py --out ../service/src/acme/logic --to rb --out ../app/lib/rules > "$h/gen.log" 2>&1 || fail gen "$h/gen.log"
{ grep '^from ' "$h/py.txt"; echo 'assert fits(BoxHolds(BoxEmpty(), BoxEmpty()))'; } > "$h/use.py"
PYTHONPATH="$h/service/src" python -B "$h/use.py"
{ grep '^import ' "$h/ts.txt"; echo 'if (!fits({ tag: "empty" })) throw new Error("fits");'; } > use.mts
node use.mts

lake -q exe leanto lint Shop > "$h/lint.txt" 2> "$h/err" || fail lint "$h/err"
said='note: `depth` calls itself as deep as its `a` makes it. Called by way of `fits` → `tooDeep` → `depth`, `flat` → `depth`.'
grep -qF "$said" "$h/lint.txt" || fail "lint doesn't say how depth is reached" "$h/lint.txt"
grep -qF "$said" "$h/gen.log" || fail "gen doesn't say how depth is reached" "$h/gen.log"
grep -rq 'Called by way of' "$h/web" "$h/service" && fail "the generated code's comments changed" "$h/gen.log"
echo "genout api-paths: passed"
