#!/bin/sh
# Upgrade path: scaffold a host with v0.7.3's init (from the tag, in a
# scratch checkout), make a user edit to the specs, then rerun this
# tree's init.sh in the same host. The upgrade must keep the host's
# Lean sources, specs and proofs byte for byte, add the Proposals
# library, bootstrap.sh and the skill, update the generation scripts
# to the bootstrap/+proofs forms, and leave gen/check and the host's
# own code working. Run in the dev image:
#   bin/dev sh tests/init/upgrade.sh [<dir>]
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-upgrade-test}"
rm -rf "$t" && mkdir -p "$t/tag" "$t/ts/src" "$t/py"
fail() { echo "tests/init/upgrade: $*" >&2; exit 1; }
git archive v0.7.3 | tar -x -C "$t/tag" || fail "extracting v0.7.3"
[ -f "$t/tag/init.sh" ] || fail "v0.7.3 has no init.sh (?)"

echo "== upgrade: a TypeScript host scaffolded by v0.7.3, then this tree's init"
h="$t/ts"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
# discounted() only: the preserved v0.7.3 example's subtotal mixes
# Nat with Nat53.val, which the new compiler emits as invalid
# mixed BigInt/number TS (reported in findings; not an init issue)
printf 'import { discounted } from "./logic/Logic.js";\nexport const total: bigint = discounted(750n, 10n);\n' > "$h/src/main.ts"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-ts.out" 2>&1 \
  || { cat "$t/old-ts.out"; fail "v0.7.3 init (ts)"; }
[ -f "$h/logic/Logic.lean" ] && [ -f "$h/logic/Specs/Logic.lean" ] || fail "v0.7.3 scaffold is not what this test expects"
grep -q 'name = "Proposals"' "$h/logic/lakefile.toml" && fail "v0.7.3 already has Proposals (test premise changed)"
echo "-- the host team's own edit" >> "$h/logic/Specs/Logic.lean"
echo "-- the host team's own rule edit" >> "$h/logic/Logic.lean"
specsum=$(cksum < "$h/logic/Specs/Logic.lean"); rulesum=$(cksum < "$h/logic/Logic.lean"); proofsum=$(cksum < "$h/logic/Proofs/Logic.lean")
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/new-ts.out" 2>&1 \
  || { cat "$t/new-ts.out"; fail "rerunning this tree's init (ts upgrade)"; }
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "upgrade changed the host's Specs/Logic.lean"
[ "$rulesum" = "$(cksum < "$h/logic/Logic.lean")" ] || fail "upgrade changed the host's Logic.lean"
[ "$proofsum" = "$(cksum < "$h/logic/Proofs/Logic.lean")" ] || fail "upgrade changed the host's Proofs/Logic.lean"
grep -q 'name = "Proposals"' "$h/logic/lakefile.toml" || { cat "$h/logic/lakefile.toml"; fail "upgrade did not add the Proposals library"; }
[ "$(grep -c 'name = "Proposals"' "$h/logic/lakefile.toml")" = 1 ] || fail "Proposals library added more than once"
[ -x "$h/logic/bootstrap.sh" ] || fail "upgrade did not write logic/bootstrap.sh"
[ -f "$h/.agents/skills/leanto/SKILL.md" ] || fail "upgrade did not install the skill"
grep -q 'bootstrap.sh lake -d logic build Logic Specs Proofs' "$h/package.json" \
  || { cat "$h/package.json"; fail "upgrade did not update logic:gen to the bootstrap form"; }
grep -q 'discountNeverRaises' "$h/src/logic/Logic.ts" || fail "upgraded host generated no TypeScript (or no approved spec)"
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "logic:check after upgrade (ts)"
(cd "$h" && tsc -p tsconfig.json --noEmit false --outDir build \
  && node --input-type=module -e 'import assert from "node:assert/strict"; import { total } from "./build/main.js"; assert.equal(total, 675n);') \
  || fail "the upgraded ts host does not run"
rm -rf "$h/build"
# and a second rerun changes nothing important (specs still the host's)
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root" --no-build) > "$t/new-ts2.out" 2>&1 \
  || { cat "$t/new-ts2.out"; fail "second upgraded init (ts)"; }
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "the second upgrade run changed the host's specs"

echo "== upgrade: a Python host scaffolded by v0.7.3, then this tree's init"
h="$t/py"
printf '[project]\nname = "shop"\nversion = "0.1.0"\n' > "$h/pyproject.toml"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-py.out" 2>&1 \
  || { cat "$t/old-py.out"; fail "v0.7.3 init (py)"; }
specsum=$(cksum < "$h/logic/Specs/Logic.lean")
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/new-py.out" 2>&1 \
  || { cat "$t/new-py.out"; fail "rerunning this tree's init (py upgrade)"; }
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "upgrade changed the py host's specs"
[ -x "$h/logic/bootstrap.sh" ] || fail "py upgrade did not write bootstrap.sh"
(cd "$h" && python -c '
from logic_gen.logic import discounted
assert discounted(750, 10) == 675') \
  || fail "the upgraded py host does not run"
(cd "$h" && bin/logic check) > /dev/null 2>&1 || fail "bin/logic check after upgrade (py)"

echo "upgrade: v0.7.3 ts+py hosts keep their specs/edits, gain Proposals/bootstrap/skill, and work ok"
