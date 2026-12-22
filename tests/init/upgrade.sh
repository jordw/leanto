#!/bin/sh
# Upgrade path: scaffold a host with v0.7.3's init (from the tag, in a
# scratch checkout), make a user edit to the specs, then rerun this
# tree's init.sh in the same host. The upgrade must keep the host's
# Lean sources, specs and proofs byte for byte, add the Proposals
# library, bootstrap.sh and the skill, update the generation scripts
# to the bootstrap/+proofs forms, and leave gen/check and the host's
# own code working. Run in the dev image:
#   bin/dev sh tests/init/upgrade.sh [<dir>] [tag|<part>]
# `tag` unpacks and builds the previous release; the parts then each upgrade a
# host of their own, so that they can run side by side. Default: all.
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-upgrade-test}"
part="${2:-all}"
in_part() { [ "$part" = all ] || [ "$part" = "$1" ]; }
fail() { echo "tests/init/upgrade: $*" >&2; exit 1; }
case "$part" in all|tag|ts|py|git-pinned|own-name|rerun|own-libs|named-libs|no-globs) ;; *) fail "no part '$part'" ;; esac
if in_part tag; then
rm -rf "$t" && mkdir -p "$t/tag"
git archive v0.7.3 | tar -x -C "$t/tag" || fail "extracting v0.7.3"
[ -f "$t/tag/init.sh" ] || fail "v0.7.3 has no init.sh (?)"
# built once, here: every host below that requires it by path uses this build
(cd "$t/tag" && lake build leanto leanto-init) > "$t/tag.out" 2>&1 || { cat "$t/tag.out"; fail "building v0.7.3"; }
fi

if in_part ts; then
echo "== upgrade: a TypeScript host scaffolded by v0.7.3, then this tree's init"
h="$t/ts"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
# the preserved v0.7.3 example under the new compiler: Nat53 values
# are {val: bigint} objects, lists are rt.List cons cells
printf 'import { subtotal, discounted, type LineItem } from "./logic/Logic.js";\nconst items = [{ sku: "a", unitCents: 250n, qty: { val: 3n } } as LineItem];\nexport const total: bigint = discounted(subtotal(items), 10n);\n' > "$h/src/main.ts"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-ts.out" 2>&1 \
  || { cat "$t/old-ts.out"; fail "v0.7.3 init (ts)"; }
[ -f "$h/logic/Logic.lean" ] && [ -f "$h/logic/Specs/Logic.lean" ] || fail "v0.7.3 scaffold is not what this test expects"
grep -q 'name = "Proposals"' "$h/logic/lakefile.toml" && fail "v0.7.3 already has Proposals (test premise changed)"
echo "-- the host team's own edit" >> "$h/logic/Specs/Logic.lean"
echo "-- the host team's own rule edit" >> "$h/logic/Logic.lean"
specsum=$(cksum < "$h/logic/Specs/Logic.lean"); rulesum=$(cksum < "$h/logic/Logic.lean"); proofsum=$(cksum < "$h/logic/Proofs/Logic.lean")
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/new-ts.out" 2>&1 \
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
fi

if in_part py; then
echo "== upgrade: a Python host scaffolded by v0.7.3, then this tree's init"
h="$t/py"; mkdir -p "$h"
printf '[project]\nname = "shop"\nversion = "0.1.0"\n' > "$h/pyproject.toml"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-py.out" 2>&1 \
  || { cat "$t/old-py.out"; fail "v0.7.3 init (py)"; }
specsum=$(cksum < "$h/logic/Specs/Logic.lean")
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/new-py.out" 2>&1 \
  || { cat "$t/new-py.out"; fail "rerunning this tree's init (py upgrade)"; }
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "upgrade changed the py host's specs"
[ -x "$h/logic/bootstrap.sh" ] || fail "py upgrade did not write bootstrap.sh"
(cd "$h" && python -c '
from logic_gen.logic import discounted
assert discounted(750, 10) == 675') \
  || fail "the upgraded py host does not run"
(cd "$h" && bin/logic check) > /dev/null 2>&1 || fail "bin/logic check after upgrade (py)"
fi

if in_part git-pinned; then
echo "== upgrade: a git-pinned v0.7.3 host, upgraded with --ref (and the path form above)"
h="$t/gitpin"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && LEANTO_GIT_URL="file://$root" sh "$t/tag/init.sh" --yes --ref v0.7.3 --no-build) > "$t/old-git.out" 2>&1 \
  || { cat "$t/old-git.out"; fail "v0.7.3 init (git-pinned)"; }
grep -qF 'rev = "v0.7.3"' "$h/logic/lakefile.toml" || { cat "$h/logic/lakefile.toml"; fail "the git-pinned host does not pin v0.7.3 by git rev"; }
specsum=$(cksum < "$h/logic/Specs/Logic.lean")
(cd "$h" && LEANTO_GIT_URL="file://$root" sh "$root/init.sh" --yes --ref main --no-build) > "$t/new-git.out" 2>&1 \
  || { cat "$t/new-git.out"; fail "git-pinned upgrade (--ref main)"; }
grep -q 'updated the leanto requirement' "$t/new-git.out" || { cat "$t/new-git.out"; fail "the git-pinned upgrade did not run the new init (require not rewritten)"; }
grep -q 'name = "Proposals"' "$h/logic/lakefile.toml" || fail "git-pinned upgrade did not add Proposals (old init ran?)"
[ -x "$h/logic/bootstrap.sh" ] || fail "git-pinned upgrade wrote no bootstrap.sh (old init ran?)"
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "git-pinned upgrade changed the host's specs"
if grep -q 'rev = "v0.7.3"' "$h/logic/lakefile.toml"; then fail "git-pinned upgrade kept the v0.7.3 rev"; fi
fi

if in_part own-name; then
echo "== upgrade: an existing project with its own module name gets no starter files"
h="$t/shopmod"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --name Shop --no-build) > "$t/old-shop.out" 2>&1 \
  || { cat "$t/old-shop.out"; fail "v0.7.3 init (--name Shop)"; }
[ -f "$h/logic/Specs/Shop.lean" ] || fail "v0.7.3 --name Shop scaffold is not what this test expects"
specsum=$(cksum < "$h/logic/Specs/Shop.lean")
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root" --no-build) > "$t/new-shop.out" 2>&1 \
  || { cat "$t/new-shop.out"; fail "upgrade of the Shop project"; }
[ ! -e "$h/logic/Logic.lean" ] || fail "upgrade wrote a starter Logic.lean into an existing project"
[ ! -e "$h/logic/Specs/Logic.lean" ] || fail "upgrade wrote starter Specs/Logic.lean (naming discounted/subtotal) into an existing project"
[ ! -e "$h/logic/Proofs/Logic.lean" ] || fail "upgrade wrote starter Proofs/Logic.lean into an existing project"
[ "$specsum" = "$(cksum < "$h/logic/Specs/Shop.lean")" ] || fail "upgrade changed Specs/Shop.lean"
grep -q 'Specs/Shop.lean' "$t/new-shop.out" || { cat "$t/new-shop.out"; fail "upgrade does not report the host's own Specs/Shop.lean"; }
fi

if in_part rerun; then
echo "== upgrade: plain rerun of a newer init.sh upgrades a tag pin; a sha pin is kept with the command"
h="$t/plainrerun"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && LEANTO_GIT_URL="file://$root" sh "$t/tag/init.sh" --yes --ref v0.7.3 --no-build) > "$t/old-plain.out" 2>&1 \
  || { cat "$t/old-plain.out"; fail "v0.7.3 init (plain rerun host)"; }
grep -qF 'rev = "v0.7.3"' "$h/logic/lakefile.toml" || fail "plain-rerun host does not pin the tag"
head_sha=$(git rev-parse HEAD)
(cd "$h" && LEANTO_GIT_URL="file://$root" LEANTO_INIT_REF="$head_sha" sh "$root/init.sh" --yes --no-build) > "$t/new-plain.out" 2>&1 \
  || { cat "$t/new-plain.out"; fail "plain rerun upgrade"; }
grep -q 'updated the leanto requirement' "$t/new-plain.out" || { cat "$t/new-plain.out"; fail "plain rerun did not rewrite the tag pin"; }
grep -qF "rev = \"$head_sha\"" "$h/logic/lakefile.toml" || { cat "$h/logic/lakefile.toml"; fail "plain rerun did not pin the new ref"; }
[ -x "$h/logic/bootstrap.sh" ] || fail "plain rerun did not run the new init (no bootstrap.sh)"
before=$(cksum < "$h/logic/lakefile.toml")
(cd "$h" && LEANTO_GIT_URL="file://$root" LEANTO_INIT_REF="$head_sha" sh "$root/init.sh" --yes --no-build) > "$t/new-plain2.out" 2>&1 \
  || { cat "$t/new-plain2.out"; fail "plain rerun of a sha-pinned host"; }
grep -q 'keeping your pinned leanto' "$t/new-plain2.out" || { cat "$t/new-plain2.out"; fail "sha-pinned plain rerun does not print the upgrade command"; }
grep -qF 'sh init.sh --ref main' "$t/new-plain2.out" || fail "sha-pinned message lacks the exact upgrade command"
[ "$before" = "$(cksum < "$h/logic/lakefile.toml")" ] || fail "plain rerun rewrote a sha pin"
fi

if in_part own-libs; then
echo "== upgrade: specs/proofs in differently named libraries are detected and wired"
h="$t/customlibs"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-custom.out" 2>&1 \
  || { cat "$t/old-custom.out"; fail "v0.7.3 init (custom libs host)"; }
mv "$h/logic/Specs" "$h/logic/Contracts"
mv "$h/logic/Proofs" "$h/logic/ContractProofs"
sed -i 's/import Specs\./import Contracts./' "$h/logic/ContractProofs/Logic.lean"
sed -i 's/name = "Specs"/name = "Contracts"/; s/Specs\.+/Contracts.+/' "$h/logic/lakefile.toml"
sed -i 's/name = "Proofs"/name = "ContractProofs"/; s/Proofs\.+/ContractProofs.+/' "$h/logic/lakefile.toml"
sed -i 's/"Specs"/"Contracts"/; s/"Proofs"/"ContractProofs"/' "$h/logic/lakefile.toml"
specsum=$(cksum < "$h/logic/Contracts/Logic.lean")
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/new-custom.out" 2>&1 \
  || { cat "$t/new-custom.out"; fail "upgrade of the custom-libs host"; }
[ "$specsum" = "$(cksum < "$h/logic/Contracts/Logic.lean")" ] || fail "upgrade changed the custom specs"
grep -q 'build Logic Contracts ContractProofs' "$h/package.json" || { cat "$h/package.json"; fail "logic:gen does not build Contracts/ContractProofs"; }
grep -qF -- '--proofs Contracts ContractProofs' "$h/package.json" || fail "logic:gen --proofs does not name the custom libs"
grep -qF 'check Contracts proposals ContractProofs' "$h/package.json" || fail "logic:check does not name the custom dirs"
grep -q 'name = "Specs"' "$h/logic/lakefile.toml" && fail "upgrade added an unused Specs library beside Contracts"
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "logic:check on the custom-libs host"
rm -rf "$h/src/logic"
(cd "$h" && npm run logic:gen) > "$t/custom-bare.out" 2>&1 || { cat "$t/custom-bare.out"; fail "regeneration on the custom-libs host"; }
[ -f "$h/src/logic/Logic.ts" ] || fail "regeneration did not recreate src/logic on the custom-libs host"
grep -q 'discountNeverRaises' "$h/src/logic/Logic.ts" || fail "custom-libs gen lost the approved contracts"
fi

if in_part named-libs; then
echo "== upgrade: obscure library names work via --specs/--proofs"
h="$t/obscurelibs"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-obscure.out" 2>&1 \
  || { cat "$t/old-obscure.out"; fail "v0.7.3 init (obscure libs host)"; }
mv "$h/logic/Specs" "$h/logic/LibA"; mv "$h/logic/Proofs" "$h/logic/LibB"
sed -i 's/import Specs\./import LibA./' "$h/logic/LibB/Logic.lean"
sed -i 's/name = "Specs"/name = "LibA"/; s/Specs\.+/LibA.+/' "$h/logic/lakefile.toml"
sed -i 's/name = "Proofs"/name = "LibB"/; s/Proofs\.+/LibB.+/' "$h/logic/lakefile.toml"
sed -i 's/"Specs"/"LibA"/; s/"Proofs"/"LibB"/' "$h/logic/lakefile.toml"
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root" --specs LibA --proofs LibB) > "$t/new-obscure.out" 2>&1 \
  || { cat "$t/new-obscure.out"; fail "upgrade with --specs/--proofs"; }
grep -qF -- '--proofs LibA LibB' "$h/package.json" || { cat "$h/package.json"; fail "--specs/--proofs not wired into logic:gen"; }
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "logic:check on the obscure-libs host"
fi

if in_part no-globs; then
echo "== upgrade: libraries declared without globs (Lake roots them at their name) are detected"
h="$t/noglobs"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && sh "$t/tag/init.sh" --yes --leanto-path "$t/tag" --no-build) > "$t/old-noglobs.out" 2>&1 \
  || { cat "$t/old-noglobs.out"; fail "v0.7.3 init (no-globs host)"; }
mv "$h/logic/Specs" "$h/logic/AppSpec"; mv "$h/logic/Proofs" "$h/logic/AppProof"
sed -i 's/import Specs\./import AppSpec./' "$h/logic/AppProof/Logic.lean"
sed -i 's/name = "Specs"/name = "AppSpec"/; s/name = "Proofs"/name = "AppProof"/; /globs = \["Specs\.+"\]/d; /globs = \["Proofs\.+"\]/d' "$h/logic/lakefile.toml"
sed -i 's/"Specs"/"AppSpec"/; s/"Proofs"/"AppProof"/' "$h/logic/lakefile.toml"
grep -q 'globs = \["AppSpec' "$h/logic/lakefile.toml" && fail "test setup: AppSpec still has globs"
# without globs, Lake builds the library's root module, which imports the rest
printf 'import AppSpec.Logic\n' > "$h/logic/AppSpec.lean"; printf 'import AppProof.Logic\n' > "$h/logic/AppProof.lean"
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/new-noglobs.out" 2>&1 \
  || { cat "$t/new-noglobs.out"; fail "upgrade of the no-globs host"; }
grep -qF -- '--proofs AppSpec AppProof' "$h/package.json" || { cat "$h/package.json"; fail "no-globs libraries not detected (logic:gen)"; }
grep -q 'name = "Specs"' "$h/logic/lakefile.toml" && fail "upgrade added an unused Specs library beside AppSpec"
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "logic:check on the no-globs host"
fi

if in_part named-libs; then
echo "== upgrade: a rerun with --specs/--proofs removes the Specs/Proofs tables an earlier run wrote"
# the leftovers of an earlier init that did not find LibA/LibB: its
# Specs/Proofs tables and default targets, for directories that do not exist
h="$t/obscurelibs"
printf '\n[[lean_lib]]\nname = "Specs"\nglobs = ["Specs.+"]\n\n[[lean_lib]]\nname = "Proofs"\nglobs = ["Proofs.+"]\n' >> "$h/logic/lakefile.toml"
sed -i 's/^defaultTargets = \[\(.*\)\]/defaultTargets = [\1, "Specs", "Proofs"]/' "$h/logic/lakefile.toml"
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root" --specs LibA --proofs LibB) > "$t/fix-obscure.out" 2>&1 \
  || { cat "$t/fix-obscure.out"; fail "rerun with --specs/--proofs after a bad init"; }
grep -q 'name = "Specs"\|name = "Proofs"\|"Specs"\|"Proofs"' "$h/logic/lakefile.toml" \
  && { cat "$h/logic/lakefile.toml"; fail "stale Specs/Proofs tables or targets left in the lakefile"; }
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "logic:check after removing the stale tables"
fi

echo "upgrade ($part): v0.7.3 ts+py hosts keep their specs/edits, gain Proposals/bootstrap/skill, and work ok"
