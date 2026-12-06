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
#   go   init.sh in a Go module: the packages join it (go list/build/vet
#        ./... cover them, a host program runs); --go-module (a module of
#        its own, with require/replace); an old `go` line; --out outside it
#   init.sh's "predates leanto init" hint, with stand-in lakes
#   bin  the leanto binary run directly (no init.sh, no Lake project yet) in
#        a TypeScript project with its own CLAUDE.md and a bundler tsconfig;
#        and in one with no tsconfig.json (init writes one; plain tsc, node)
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
const items: readonly LineItem[] = [{ sku: "a", unitCents: 250n, qty: 3 }];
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
  assert.equal(subtotal([{ sku: "a", unitCents: 250n, qty: 3 }, { sku: "b", unitCents: 99n, qty: 1 }]), 849n);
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

echo "== init: Go host, through init.sh (the packages join the host's module)"
h="$t/go"; mkdir -p "$h/cmd/shop"
printf 'module example.com/shop\n\ngo 1.23\n' > "$h/go.mod"
cat > "$h/cmd/shop/main.go" <<'EOF'
package main

import (
	"fmt"

	"example.com/shop/gen/logic/logic"
	"example.com/shop/gen/logic/rt"
)

func main() {
	items := []logic.LineItem{{Sku: "a", UnitCents: rt.NatOf(250), Qty: 3}, {Sku: "b", UnitCents: rt.NatOf(99), Qty: 1}}
	s := logic.Subtotal(items)
	fmt.Println(s, logic.Discounted(s, rt.NatOf(15)), logic.Discounted(rt.NatOf(10), rt.NatOf(200)))
}
EOF
(cd "$h" && sh "$root/init.sh" --yes --leanto-path "$root") > "$t/go.out" 2>&1 || { cat "$t/go.out"; fail "init.sh (go) failed"; }
grep -qF 'lake exe leanto gen Logic --to go --out ../gen/logic --module example.com/shop/gen/logic --no-go-mod' "$h/bin/logic" \
  || { cat "$h/bin/logic"; fail "bin/logic (go): not generating into the host's module"; }
[ ! -e "$h/gen/logic/go.mod" ] || fail "go: a nested go.mod in gen/logic"
grep -qF 'import "example.com/shop/gen/logic/logic"' "$t/go.out" || { cat "$t/go.out"; fail "go: the import hint"; }
if grep -q -- '-replace\|add .replace' "$t/go.out"; then fail "go: a replace hint in the default layout"; fi
grep -qF 'Import `"example.com/shop/gen/logic/logic"`' "$h/AGENTS.md" || fail "go: the agents block's import path"
rendered "$h"
# ./... covers the generated packages: go list, build and vet see them
(cd "$h" && go list ./...) > "$t/go.list" || fail "go list (go host)"
grep -qx 'example.com/shop/gen/logic/logic' "$t/go.list" && grep -qx 'example.com/shop/gen/logic/rt' "$t/go.list" \
  || { cat "$t/go.list"; fail "go: ./... does not hold the generated packages"; }
(cd "$h" && go build ./... && go vet ./...) || fail "go build/vet ./... (go host)"
[ "$(cd "$h" && go run ./cmd/shop)" = "849 722 0" ] || fail "go run (go host)"
(cd "$h" && bin/logic check) > /dev/null || fail "bin/logic check (go host)"

echo "== init: Go, a module of its own (--go-module), and an old go version"
h="$t/gomod"; mkdir -p "$h/cmd/shop"
printf 'module example.com/shop\n\ngo 1.23\n' > "$h/go.mod"
sed 's|example.com/shop/gen/logic/|logic/|' "$t/go/cmd/shop/main.go" > "$h/cmd/shop/main.go"
(cd "$h" && "$leanto" init --leanto-path "$root" --go-module logic) > "$t/gomod.out" 2>&1 || { cat "$t/gomod.out"; fail "leanto init --go-module failed"; }
grep -qF -- '--out ../gen/logic --module logic ;;' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (--go-module logic)"; }
grep -qF '`go mod edit -require=logic@v0.0.0 -replace=logic=./gen/logic`' "$t/gomod.out" || { cat "$t/gomod.out"; fail "--go-module: the require/replace hint"; }
(cd "$h" && go mod edit -require=logic@v0.0.0 -replace=logic=./gen/logic && go build ./... && go vet ./...) || fail "go build (--go-module host)"
[ "$(cd "$h" && go run ./cmd/shop)" = "849 722 0" ] || fail "go run (--go-module host)"
# moving to the default layout, as changes/init-go-host-module.md says
rm "$h/bin/logic"
(cd "$h/logic" && lake exe leanto init --no-build) > "$t/gomove.out" 2>&1 || { cat "$t/gomove.out"; fail "init (moving to the host's module)"; }
(cd "$h" && bin/logic gen) > "$t/gomove-gen.out" 2>&1 || { cat "$t/gomove-gen.out"; fail "bin/logic gen (moving to the host's module)"; }
[ ! -e "$h/gen/logic/go.mod" ] || fail "go: gen kept the old gen/logic/go.mod"
(cd "$h" && go mod edit -droprequire=logic -dropreplace=logic \
  && sed -i 's|"logic/|"example.com/shop/gen/logic/|' cmd/shop/main.go && go build ./... && go vet ./...) || fail "go build (moved to the host's module)"
cmp "$h/cmd/shop/main.go" "$t/go/cmd/shop/main.go" || fail "go: the moved imports"
h="$t/goold"; mkdir -p "$h"
printf 'module "example.com/old" // comment\n\ngo 1.21.4\n' > "$h/go.mod"
(cd "$h" && "$leanto" init --leanto-path "$root" --no-build --out internal/rules/) > "$t/goold.out" 2>&1 || { cat "$t/goold.out"; fail "leanto init (go 1.21) failed"; }
grep -qF -- '--out ../internal/rules --module example.com/old/internal/rules --no-go-mod' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (--out internal/rules)"; }
grep -qF 'go.mod says go 1.21.4, and the generated code needs go 1.23 or later: run `go mod edit -go=1.23`' "$t/goold.out" || { cat "$t/goold.out"; fail "no go-version hint"; }
if (cd "$h" && "$leanto" init --leanto-path "$root" --no-build --out ../elsewhere) > "$t/goout.out" 2>&1; then fail "--out outside the Go module was accepted"; fi
grep -q 'is not inside go.mod' "$t/goout.out" || { cat "$t/goout.out"; fail "the --out ../elsewhere refusal"; }

echo "== init: init.sh's hint about old leantos, only for one without init"
# stand-in lakes (init.sh puts $ELAN_HOME/bin first on PATH): one whose
# leanto predates init (general usage), one with init
fakes="$t/fakelake"; mkdir -p "$fakes/old/bin" "$fakes/new/bin" "$t/hint"
printf '#!/bin/sh\necho "usage: leanto [--root <dir>] <command>" >&2\nexit 2\n' > "$fakes/old/bin/lake"
printf '#!/bin/sh\ncase "$*" in *--help*) echo "usage: leanto init [options]"; exit 0;; esac\necho "leanto init: no package.json, ... go.mod ...: pass --lang" >&2\nexit 2\n' > "$fakes/new/bin/lake"
chmod +x "$fakes/old/bin/lake" "$fakes/new/bin/lake"
hint() { # hint <old|new> <init.sh options>: init.sh's output (it must fail)
  k=$1; shift; rm -rf "$t/hint/logic"
  if (cd "$t/hint" && ELAN_HOME="$fakes/$k" sh "$root/init.sh" --yes "$@") > "$t/hint.out" 2>&1; then fail "init.sh with a failing leanto succeeded"; fi
}
hint old --ref v0.1.0
grep -q 'leanto v0.1.0 predates leanto init: try --ref main' "$t/hint.out" || { cat "$t/hint.out"; fail "init.sh: no hint for a leanto without init"; }
hint old --ref main
if grep -q predates "$t/hint.out"; then fail "init.sh: the hint with --ref main"; fi
hint new --ref v0.1.0
if grep -q predates "$t/hint.out"; then fail "init.sh: the hint for a leanto that has init"; fi
grep -q 'pass --lang' "$t/hint.out" || { cat "$t/hint.out"; fail "init.sh: leanto's own error is not shown"; }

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

echo "== init: a TypeScript project with no tsconfig.json"
# init chooses .ts imports and writes a tsconfig.json that allows them, so
# plain `tsc` checks and emits (rewriteRelativeImportExtensions); node runs
# the output, which package.json (no "type") makes CommonJS
h="$t/notsconfig"; mkdir -p "$h/src"
printf '{"name": "plain", "private": true}\n' > "$h/package.json"
cat > "$h/src/main.ts" <<'EOF'
import { subtotal, discounted } from "./logic/Logic.ts";
export const total: bigint = discounted(subtotal([{ sku: "a", unitCents: 250n, qty: 3 }]), 10n);
EOF
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root") > "$t/notsconfig.out" 2>&1 || { cat "$t/notsconfig.out"; fail "leanto init (no tsconfig) failed"; }
grep -q '^  created   tsconfig.json' "$t/notsconfig.out" || { cat "$t/notsconfig.out"; fail "no tsconfig.json: init did not create one"; }
if grep -q -- '--ts-imports' "$h/package.json"; then fail "no tsconfig.json: imports should be the default, .ts"; fi
(cd "$h" && tsc) || fail "plain tsc (no tsconfig.json before init)"
main=$(cd "$h" && find dist -name main.js | head -n 1)
[ -n "$main" ] || fail "tsc emitted no main.js"
(cd "$h" && node -e 'const assert = require("node:assert/strict"); assert.equal(require("./'"$main"'").total, 675n)') \
  || fail "node on tsc's output (no tsconfig.json before init)"
before=$(tree "$h")
(cd "$h" && "$leanto" init --leanto-path "$root" --no-build) > "$t/notsconfig2.out" 2>&1 || { cat "$t/notsconfig2.out"; fail "second leanto init (no tsconfig) failed"; }
[ "$before" = "$(tree "$h")" ] || fail "the second leanto init changed files (no tsconfig)"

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

echo "init: init.sh (ts, rb, py, go) and leanto init: build, gen, check, tsc/node/ruby/python/go, idempotence ok"
