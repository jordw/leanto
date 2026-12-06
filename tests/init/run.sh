#!/bin/sh
# `leanto init` and init.sh end to end (run inside the dev image, from the
# repo root: bin/dev sh tests/init/run.sh [<dir>]; bin/test runs it). Fresh host
# projects in <dir> (default ${TMPDIR:-/tmp}/leanto-init-test: outside the
# repository), leanto required from this checkout
# (--leanto-path; elan is already in the image, so init.sh installs nothing):
#   ts   init.sh in a TypeScript project (tsconfig nodenext: --ts-imports js);
#        tsc strict over the generated code and a host file that calls it;
#        then idempotence (a second run changes nothing) and an edited file
#        kept as it is
#   rb   init.sh in a Ruby project; the generated Ruby run with warnings on
#   py   init.sh in a Python project; the generated package imported and run
#   bin  the leanto binary run directly (no init.sh, no Lake project yet) in
#        a TypeScript project with its own CLAUDE.md and a bundler tsconfig
# The build, gen and `leanto check` run inside init itself.
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-test}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init: $*" >&2; exit 1; }

# init.sh's constants are the release's
v=$(sed -n 's/^version = "\(.*\)"/\1/p' lakefile.toml)
grep -q "^ref=v$v " init.sh || fail "init.sh's ref is not v$v (lakefile.toml's version)"
grep -q "^toolchain=$(cat lean-toolchain) " init.sh || fail "init.sh's toolchain is not $(cat lean-toolchain)"

# a tree's files and their checksums, outside .lake
tree() { (cd "$1" && find . -path '*/.lake' -prune -o -type f -print | LC_ALL=C sort | xargs cksum); }
# nothing left of a template's {{key}}
rendered() {
  if grep -rn --exclude-dir=.lake '{{[a-z_]*}}' "$1"; then fail "unreplaced template keys in $1 (above)"; fi
}

strict='"strict": true, "noUncheckedIndexedAccess": true, "exactOptionalPropertyTypes": true,
    "noUnusedLocals": true, "noUnusedParameters": true, "verbatimModuleSyntax": true,
    "erasableSyntaxOnly": true, "noEmit": true, "types": [], "skipLibCheck": false'

echo "== init: TypeScript host, through init.sh"
h="$t/ts"; mkdir -p "$h/src"
cat > "$h/package.json" <<'EOF'
{
  "name": "shop",
  "private": true,
  "type": "module",
  "scripts": {
    "test": "node --test"
  }
}
EOF
cat > "$h/tsconfig.json" <<EOF
{
  // a typical Node ESM setup
  "compilerOptions": { "target": "es2022", "module": "nodenext", "moduleResolution": "nodenext",
    $strict },
  "include": ["src"]
}
EOF
cat > "$h/src/main.ts" <<'EOF'
import { subtotal, discounted, type LineItem } from "./logic/Logic.js";
const items: readonly LineItem[] = [{ sku: "a", unitCents: 250n, qty: 3n }];
export const total: bigint = discounted(subtotal(items), 10n);
EOF
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/ts.out" 2>&1 || { cat "$t/ts.out"; fail "init.sh (ts) failed"; }
grep -qF '"logic:gen": "PATH=$PATH:$HOME/.elan/bin && cd logic && lake build && lake exe leanto gen Logic --to ts --out ../src/logic --ts-imports js"' "$h/package.json" \
  || { cat "$h/package.json"; fail "package.json has no logic:gen script"; }
grep -q '"test": "node --test"' "$h/package.json" || fail "package.json lost its own script"
grep -q '^src/logic/\*\* linguist-generated$' "$h/.gitattributes" || fail ".gitattributes"
grep -q 'run: npm run logic:gen' "$h/.github/workflows/logic.yml" || fail "the CI workflow"
grep -q 'leanto:begin' "$h/AGENTS.md" && grep -q 'leanto:begin' "$h/CLAUDE.md" || fail "the agents block"
grep -q 'specs proved' "$t/ts.out" || grep -q 'proved' "$t/ts.out" || { cat "$t/ts.out"; fail "leanto check did not run"; }
rendered "$h"
(cd "$h" && tsc -p tsconfig.json) || fail "tsc (ts host)"
# --ts-imports js is for tsc emitting ESM: emit, then run what it emitted
(cd "$h" && tsc -p tsconfig.json --noEmit false --outDir build && node --input-type=module -e '
  import assert from "node:assert/strict";
  import { subtotal, discounted } from "./build/logic/Logic.js";
  import { total } from "./build/main.js";
  assert.equal(subtotal([{ sku: "a", unitCents: 250n, qty: 3n }, { sku: "b", unitCents: 99n, qty: 1n }]), 849n);
  assert.equal(discounted(849n, 15n), 722n);
  assert.equal(discounted(10n, 200n), 0n);
  assert.equal(total, 675n);') && rm -rf "$h/build" || fail "node (ts host)"

echo "== init: a second run changes nothing"
before=$(tree "$h")
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/ts2.out" 2>&1 || { cat "$t/ts2.out"; fail "second init.sh (ts) failed"; }
[ "$before" = "$(tree "$h")" ] || { diff "$before" "$(tree "$h")" || true; fail "the second run changed files"; }
if grep -E '^  (created|updated|replaced|completed|kept) ' "$t/ts2.out"; then fail "the second run reports changes (above)"; fi

echo "== init: a file the user changed is kept, --force replaces it"
echo "-- mine" >> "$h/logic/Logic.lean"
edited=$(cksum < "$h/logic/Logic.lean")
(cd "$h/logic" && lake exe leanto init --no-build) > "$t/ts3.out" 2>&1 || { cat "$t/ts3.out"; fail "init in logic/ failed"; }
grep -q '^  kept      logic/Logic.lean' "$t/ts3.out" || { cat "$t/ts3.out"; fail "an edited file is not reported kept"; }
[ "$edited" = "$(cksum < "$h/logic/Logic.lean")" ] || fail "an edited file was overwritten without --force"
(cd "$h/logic" && lake exe leanto init --no-build --force) > "$t/ts4.out" 2>&1 || { cat "$t/ts4.out"; fail "init --force failed"; }
[ "$before" = "$(tree "$h")" ] || fail "--force did not restore the file"
# init.sh refuses a lakefile that does not require leanto
mkdir -p "$t/other/logic" && printf 'name = "other"\n' > "$t/other/logic/lakefile.toml" && echo '{}' > "$t/other/package.json"
if (cd "$t/other" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/other.out" 2>&1; then fail "init.sh replaced a lakefile without --force"; fi
grep -q 'does not require leanto' "$t/other.out" || { cat "$t/other.out"; fail "init.sh's refusal"; }

echo "== init: Ruby host, through init.sh"
h="$t/rb"; mkdir -p "$h"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/rb.out" 2>&1 || { cat "$t/rb.out"; fail "init.sh (rb) failed"; }
[ -x "$h/bin/logic" ] || fail "bin/logic"
rendered "$h"
(cd "$h" && ruby -w -e '
  require_relative "lib/logic/logic"
  items = [Logic::LineItem.new(sku: "a", unit_cents: 250, qty: 3), Logic::LineItem.new(sku: "b", unit_cents: 99, qty: 1)]
  raise "subtotal" unless Logic.subtotal(items) == 849
  raise "discounted" unless Logic.discounted(849, 15) == 722 && Logic.discounted(10, 200) == 0') || fail "ruby (rb host)"
(cd "$h" && bin/logic check) > /dev/null || fail "bin/logic check (rb host)"
# a root module named like a Ruby constant is refused before anything is written
mkdir -p "$t/rbdata" && printf 'source "https://rubygems.org"\n' > "$t/rbdata/Gemfile"
if (cd "$t/rbdata" && "$leanto" init --leanto-path "$root" --name Data --no-build) > "$t/rbdata.out" 2>&1; then fail "leanto init --lang rb --name Data was accepted"; fi
grep -q 'Ruby already has a constant' "$t/rbdata.out" || { cat "$t/rbdata.out"; fail "the --name Data refusal"; }

echo "== init: Python host, through init.sh"
h="$t/py"; mkdir -p "$h"
printf '[project]\nname = "shop"\nversion = "0.1.0"\n' > "$h/pyproject.toml"
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/py.out" 2>&1 || { cat "$t/py.out"; fail "init.sh (py) failed"; }
rendered "$h"
(cd "$h" && python -W error -c '
from logic_gen.logic import LineItem, subtotal, discounted
items = (LineItem(sku="a", unit_cents=250, qty=3), LineItem(sku="b", unit_cents=99, qty=1))
assert subtotal(items) == 849
assert discounted(849, 15) == 722 and discounted(10, 200) == 0') || fail "python (py host)"

echo "== init: the leanto binary directly, no init.sh"
h="$t/bin"; mkdir -p "$h/src"
printf '{"name": "web", "dependencies": {}}\n' > "$h/package.json"
printf '# Web\n\nOur own instructions.\n' > "$h/CLAUDE.md"
cat > "$h/tsconfig.json" <<EOF
{ "compilerOptions": { "target": "es2022", "module": "esnext", "moduleResolution": "bundler",
    $strict },
  "include": ["src"] }
EOF
cat > "$h/src/main.ts" <<'EOF'
import { subtotal } from "./logic/Logic";
export const total: bigint = subtotal([]);
EOF
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root") > "$t/bin.out" 2>&1 || { cat "$t/bin.out"; fail "leanto init (binary) failed"; }
cmp "$h/logic/lakefile.toml" "$t/ts/logic/lakefile.toml" || fail "init.sh and leanto init write different lakefiles"
grep -q -- '--ts-imports bare' "$h/package.json" || fail "bundler tsconfig: --ts-imports bare"
head -3 "$h/CLAUDE.md" | grep -q 'Our own instructions.' || fail "CLAUDE.md lost its content"
[ "$(grep -c 'leanto:begin' "$h/CLAUDE.md")" = 1 ] || fail "CLAUDE.md: one leanto block"
rendered "$h"
(cd "$h" && tsc -p tsconfig.json) || fail "tsc (binary host)"
before=$(tree "$h")
(cd "$h" && "$leanto" init --leanto-path "$root" --no-build) > "$t/bin2.out" 2>&1 || { cat "$t/bin2.out"; fail "second leanto init failed"; }
[ "$before" = "$(tree "$h")" ] || fail "the second leanto init changed files"

echo "== init: lake not on PATH (a shell opened before elan was installed)"
# a home whose ~/.elan/bin/lake is the image's; PATH without /elan/bin
fake="$t/home"; mkdir -p "$fake/.elan/bin"
printf '#!/bin/sh\nELAN_HOME=/elan exec /elan/bin/lake "$@"\n' > "$fake/.elan/bin/lake"
chmod +x "$fake/.elan/bin/lake"
nolake=$(echo "$PATH" | tr : '\n' | grep -v '^/elan/bin$' | paste -sd: -)
(cd "$t/ts" && env -u ELAN_HOME HOME="$fake" PATH="$nolake" npm run logic:check) > "$t/nolake-ts.out" 2>&1 \
  || { cat "$t/nolake-ts.out"; fail "npm run logic:check without lake on PATH"; }
(cd "$t/rb" && env -u ELAN_HOME HOME="$fake" PATH="$nolake" bin/logic check) > "$t/nolake-rb.out" 2>&1 \
  || { cat "$t/nolake-rb.out"; fail "bin/logic check without lake on PATH"; }
# init.sh installing elan: a stand-in curl whose "installer" puts lake in ~/.elan/bin
home2="$t/home2"; mkdir -p "$home2/bin" "$t/elan/src"
printf '#!/bin/sh\necho "mkdir -p \\$HOME/.elan/bin && cp %s \\$HOME/.elan/bin/lake"\n' "$fake/.elan/bin/lake" > "$home2/bin/curl"
chmod +x "$home2/bin/curl"
echo '{}' > "$t/elan/package.json"
(cd "$t/elan" && env -u ELAN_HOME HOME="$home2" PATH="$home2/bin:$nolake" sh "$root/init.sh" --yes --leanto-path "$root" --no-build) > "$t/elan.out" 2>&1 \
  || { cat "$t/elan.out"; fail "init.sh installing elan failed"; }
[ -x "$home2/.elan/bin/lake" ] || { cat "$t/elan.out"; fail "the stand-in elan installer did not run"; }
grep -q 'open a new terminal or run \. ~/\.elan/env' "$t/elan.out" || { cat "$t/elan.out"; fail "init.sh: no new-terminal hint after installing elan"; }
if grep -q 'open a new terminal' "$t/ts.out"; then fail "init.sh: the new-terminal hint without installing elan"; fi

echo "init: init.sh (ts, rb, py) and leanto init: build, gen, check, tsc/node/ruby/python, idempotence ok"
