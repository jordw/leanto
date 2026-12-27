#!/bin/sh
# `leanto init` and init.sh end to end (run inside the dev image, from the
# repo root: bin/dev sh tests/init/run.sh [<dir> [a|b]]; bin/test runs it). Fresh host
# projects in <dir> (default ${TMPDIR:-/tmp}/leanto-init-test: outside the
# repository), leanto required from this checkout
# (--leanto-path; elan is already in the image, so init.sh installs nothing):
#   ts   init.sh in a TypeScript project (tsconfig nodenext: --ts-imports js,
#        an eslint flat config): leanto init runs, leanto is built; tsc
#        strict over the generated code and a host file that calls it; then
#        idempotence (a second run changes nothing), an edited file of
#        leanto's kept (--force replaces it), the user's Lean never replaced,
#        even with --force
#   rb   (also) a broken proof blocks `bin/logic gen` and `check`, not `bin/logic gen-dev`;
#        `bin/logic eval` gives what the generated Ruby computes; RuboCop and
#        Steep configurations get the exclude
#   py   (also) a src layout: generated inside the package; ruff's exclude;
#        `init --out` moves everything that names the output, and is
#        remembered; the Next hint names the user's functions
#   java a Maven project: src/generated/java, --package from the groupId,
#        build-helper-maven-plugin added; javac over generated and host code
#   --ref main is pinned to its commit (init.sh and leanto init alike)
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
grep -q "^ref=\${LEANTO_INIT_REF:-v$v} " init.sh || fail "init.sh's ref is not v$v (lakefile.toml's version)"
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

# part a: TypeScript, Ruby, Python, and what reuses their hosts; part b: Java,
# Go, init.sh's hints and pins. tests/lanes/init.sh runs the two side by side.
part="${2:-all}"
if [ "$part" != b ]; then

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
cat > "$h/eslint.config.js" <<'EOF'
import js from "@eslint/js";
import tseslint from "typescript-eslint";

export default tseslint.config(
  js.configs.recommended,
  ...tseslint.configs.recommendedTypeChecked,
);
EOF
cat > "$h/src/main.ts" <<'EOF'
import { subtotal, discounted, type LineItem } from "./logic/Logic/Api.js";
const items: readonly LineItem[] = [{ sku: "a", unitCents: 250n, qty: 3n }];
export const total: bigint = discounted(subtotal(items), 10n);
EOF
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/ts.out" 2>&1 || { cat "$t/ts.out"; fail "init.sh (ts) failed"; }
grep -qE '"logic:gen": "LEANTO_HOST_COMMAND=.npm run logic:gen. sh logic/bootstrap.sh lake -d logic exe leanto --root logic models update"' "$h/package.json" \
  || { cat "$h/package.json"; fail "package.json has no logic:gen script (models update)"; }
grep -q '^ts = "../src/logic"$' "$h/logic/leanto.toml" && grep -q '^ts-imports = "js"$' "$h/logic/leanto.toml" \
  || { cat "$h/logic/leanto.toml"; fail "leanto.toml: out/ts-imports"; }
grep -qE '"logic:gen-dev": "LEANTO_HOST_COMMAND=.npm run logic:gen-dev. sh logic/bootstrap.sh lake -d logic exe leanto --root logic models update --without-proofs"' "$h/package.json" \
  || { cat "$h/package.json"; fail "package.json has no rules-only logic:gen-dev script"; }
if grep -q 'logic:gen-dev.*--proofs' "$h/package.json"; then fail "logic:gen-dev passes --proofs (it must stay rules-only)"; fi
grep -qE '"logic:check": "LEANTO_HOST_COMMAND=.npm run logic:check. sh logic/bootstrap.sh lake -d logic exe leanto --root logic models check"' "$h/package.json" \
  || { cat "$h/package.json"; fail "package.json: logic:check is not models check"; }
grep -q '"test": "node --test"' "$h/package.json" || fail "package.json lost its own script"
grep -q '^src/logic/\*\* linguist-generated$' "$h/.gitattributes" || fail ".gitattributes"
grep -q 'run: npm run logic:gen' "$h/.github/workflows/logic.yml" || fail "the CI workflow"
grep -q 'leanto:begin' "$h/AGENTS.md" && grep -q 'leanto:begin' "$h/CLAUDE.md" || fail "the agents block"
grep -qE 'specs proved|functions proved|build, check, gen ok' "$t/ts.out" || { cat "$t/ts.out"; fail "leanto check did not run"; }
rendered "$h"
grep -q '^init.sh: running lake exe leanto init in logic/' "$t/ts.out" || { cat "$t/ts.out"; fail "init.sh did not run leanto init"; }
# the checkout is beside the project's lakefile's directory: a relative path, no warning
if grep -q '^path = "/' "$h/logic/lakefile.toml"; then cat "$h/logic/lakefile.toml"; fail "lakefile.toml requires leanto from an absolute path"; fi
if grep -q 'absolute path of this machine' "$t/ts.out"; then cat "$t/ts.out"; fail "a warning for a relative path"; fi
[ -x "$root/.lake/build/bin/leanto" ] || fail "leanto was not built"
sed -n '/^export default tseslint.config(/,/^);/p' "$h/eslint.config.js" | sed -n 2p | grep -qF '{ ignores: ["src/logic/"] }, // generated by leanto' \
  || { cat "$h/eslint.config.js"; fail "eslint: no ignore for src/logic/ at the head of the config"; }
[ -f "$h/logic/.leanto-init.json" ] || fail "no logic/.leanto-init.json"
(cd "$h" && tsc -p tsconfig.json) || fail "tsc (ts host)"
# --ts-imports js is for tsc emitting ESM: emit, then run what it emitted
(cd "$h" && tsc -p tsconfig.json --noEmit false --outDir build && node --input-type=module -e '
  import assert from "node:assert/strict";
  import { subtotal, discounted } from "./build/logic/Logic/Api.js";
  import { total } from "./build/main.js";
  assert.equal(subtotal([{ sku: "a", unitCents: 250n, qty: 3n }, { sku: "b", unitCents: 99n, qty: 1n }]), 849n);
  assert.equal(discounted(849n, 15n), 722n);
  assert.equal(discounted(10n, 200n), 0n);
  assert.equal(total, 675n);') && rm -rf "$h/build" || fail "node (ts host)"

# npm run logic:eval: Lean's value, which the generated TypeScript must equal
(cd "$h" && npm run -s logic:eval -- 'discounted 849 15') > "$t/ts-eval.json" 2> "$t/ts-eval.err" || { cat "$t/ts-eval.err"; fail "npm run logic:eval"; }
(cd "$h" && tsc -p tsconfig.json --noEmit false --outDir build && node --input-type=module -e '
  import { readFileSync } from "node:fs";
  import { discounted } from "./build/logic/Logic/Api.js";
  const lean = BigInt(JSON.parse(readFileSync(process.argv[1], "utf8")));
  if (lean !== discounted(849n, 15n)) throw new Error(`eval gave ${lean}`);' "$t/ts-eval.json") && rm -rf "$h/build" || fail "logic:eval (ts host)"

echo "== init: a second run changes nothing"
before=$(tree "$h")
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/ts2.out" 2>&1 || { cat "$t/ts2.out"; fail "second init.sh (ts) failed"; }
[ "$before" = "$(tree "$h")" ] || { diff "$before" "$(tree "$h")" || true; fail "the second run changed files"; }
if grep -E '^  (created|updated|replaced|completed|kept) ' "$t/ts2.out"; then fail "the second run reports changes (above)"; fi

echo "== init: leanto's files the user changed are kept (--force replaces them); the user's Lean never is"
echo "# mine" >> "$h/.github/workflows/logic.yml"
echo "-- mine" >> "$h/logic/Logic/Api.lean"
edited=$(cksum < "$h/logic/Logic/Api.lean")
(cd "$h/logic" && lake exe leanto init --no-build) > "$t/ts3.out" 2>&1 || { cat "$t/ts3.out"; fail "init in logic/ failed"; }
grep -q '^  kept      .github/workflows/logic.yml' "$t/ts3.out" || { cat "$t/ts3.out"; fail "an edited workflow is not reported kept"; }
grep -q '^  yours     logic/Logic/Api.lean' "$t/ts3.out" || { cat "$t/ts3.out"; fail "an edited Api.lean is not reported as the user's"; }
grep -q '# mine' "$h/.github/workflows/logic.yml" || fail "an edited workflow was overwritten without --force"
(cd "$h/logic" && lake exe leanto init --no-build --force) > "$t/ts4.out" 2>&1 || { cat "$t/ts4.out"; fail "init --force failed"; }
if grep -q '# mine' "$h/.github/workflows/logic.yml"; then fail "--force did not restore the workflow"; fi
[ "$edited" = "$(cksum < "$h/logic/Logic/Api.lean")" ] || fail "--force replaced the user's Api.lean"
sed -i '$d' "$h/logic/Logic/Api.lean"
[ "$before" = "$(tree "$h")" ] || fail "--force did not restore the tree"
# init.sh refuses a lakefile that does not require leanto
mkdir -p "$t/other/logic" && printf 'name = "other"\n' > "$t/other/logic/lakefile.toml" && echo '{}' > "$t/other/package.json"
if (cd "$t/other" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/other.out" 2>&1; then fail "init.sh replaced a lakefile without --force"; fi
grep -q 'does not require leanto' "$t/other.out" || { cat "$t/other.out"; fail "init.sh's refusal"; }

echo "== init: Ruby host, through init.sh"
h="$t/rb"; mkdir -p "$h"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
printf 'AllCops:\n  NewCops: enable\n\nStyle/StringLiterals:\n  EnforcedStyle: double_quotes\n' > "$h/.rubocop.yml"
printf 'target :lib do\n  signature "sig"\n  check "lib"\nend\n' > "$h/Steepfile"
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/rb.out" 2>&1 || { cat "$t/rb.out"; fail "init.sh (rb) failed"; }
[ -x "$h/bin/logic" ] || fail "bin/logic"
grep -qF 'run gen exe leanto --root "$dir" models update "$@" ;;' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (rb): gen"; }
grep -qF 'run gen-dev exe leanto --root "$dir" models update --without-proofs "$@" ;;' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (rb): gen-dev"; }
grep -qF 'run check exe leanto --root "$dir" models check "$@" ;;' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (rb): check is not models check"; }
# RuboCop: AllCops gets an Exclude; Steep: the signatures and an ignore, in the target
[ "$(sed -n 1,4p "$h/.rubocop.yml")" = 'AllCops:
  Exclude:
    - "lib/logic/**/*" # generated by leanto
  NewCops: enable' ] || { cat "$h/.rubocop.yml"; fail ".rubocop.yml: no Exclude of lib/logic"; }
[ "$(sed -n 2,3p "$h/Steepfile")" = '  signature "lib/logic/sig"
  ignore "lib/logic" # generated by leanto' ] || { cat "$h/Steepfile"; fail "Steepfile: no signature/ignore for lib/logic"; }
rendered "$h"
(cd "$h" && ruby -w -e '
  require_relative "lib/logic/logic/api"
  items = [Logic::Api::LineItem.new("a", 250, 3), Logic::Api::LineItem.new("b", 99, 1)]
  raise "subtotal" unless Logic::Api.subtotal(items) == 849
  raise "discounted" unless Logic::Api.discounted(849, 15) == 722 && Logic::Api.discounted(10, 200) == 0') || fail "ruby (rb host)"
(cd "$h" && bin/logic check) > /dev/null || fail "bin/logic check (rb host)"
echo "== init: bin/logic eval (rb): Lean's value, as JSON"
(cd "$h" && ruby -e '
  require "json"
  items = [{ sku: "a", unitCents: "250", qty: "3" }, { sku: "b", unitCents: "99", qty: "1" }]
  File.write("items.json", JSON.generate(items))') || fail "ruby: writing items.json"
(cd "$h" && bin/logic eval subtotal items.json) > "$t/rb-eval.json" 2> "$t/rb-eval.err" || { cat "$t/rb-eval.err"; fail "bin/logic eval subtotal items.json"; }
(cd "$h/lib" && ../bin/logic eval 'discounted (subtotal #[])' - < "$t/rb-eval.json") > "$t/rb-eval2.json" 2> "$t/rb-eval.err" \
  || { cat "$t/rb-eval.err"; fail "bin/logic eval with stdin, from a subdirectory"; }
(cd "$h" && ruby -e '
  require_relative "lib/logic/logic/api"
  require "json"
  items = JSON.parse(File.read("items.json")).map { |i| Logic::Api::LineItem.new(i["sku"], Integer(i["unitCents"], 10), Integer(i["qty"], 10)) }
  lean = Integer(JSON.parse(File.read(ARGV[0])), 10)
  raise "eval: #{lean} is not what the Ruby computes" unless lean == Logic::Api.subtotal(items)
  lean2 = Integer(JSON.parse(File.read(ARGV[1])), 10)
  raise "eval 2: #{lean2}" unless lean2 == Logic::Api.discounted(Logic::Api.subtotal([]), lean)' "$t/rb-eval.json" "$t/rb-eval2.json") || fail "eval (rb host)"
if (cd "$h" && bin/logic eval 'subtotal' nope.json) > /dev/null 2>&1; then fail "eval of a missing file succeeded"; fi
if (cd "$h" && bin/logic eval 'subtotal #[] +' ) > /dev/null 2> "$t/rb-eval.err"; then fail "eval of a bad term succeeded"; fi
grep -q 'leanto eval' "$t/rb-eval.err" || { cat "$t/rb-eval.err"; fail "eval: no error for a bad term"; }
rm "$h/items.json"
echo "== init: a broken proof blocks bin/logic gen and check, not bin/logic gen-dev"
cp "$h/logic/Logic/Proof.lean" "$t/Proof.lean"
sed -i 's/  omega/  rfl/' "$h/logic/Logic/Proof.lean"
echo '@[leanto] def doubled (n : Nat) : Nat := 2 * n' >> "$h/logic/Logic/Api.lean"
if (cd "$h" && bin/logic gen) > "$t/rb-gen.out" 2>&1; then fail "bin/logic gen passed with a broken proof"; fi
(cd "$h" && bin/logic gen-dev) > "$t/rb-gendev.out" 2>&1 || { cat "$t/rb-gendev.out"; fail "bin/logic gen-dev with a broken proof"; }
grep -q 'def doubled\|def self.doubled' "$h/lib/logic/logic/api.rb" || fail "bin/logic gen-dev did not regenerate"
if (cd "$h" && bin/logic check) > "$t/rb-check.out" 2>&1; then fail "bin/logic check passed with a broken proof"; fi
cp "$t/Proof.lean" "$h/logic/Logic/Proof.lean"
sed -i '$d' "$h/logic/Logic/Api.lean"
(cd "$h" && bin/logic gen && bin/logic check) > /dev/null 2>&1 || fail "bin/logic gen/check after restoring"
# a root module named like a Ruby constant is refused before anything is written
mkdir -p "$t/rbdata" && printf 'source "https://rubygems.org"\n' > "$t/rbdata/Gemfile"
if (cd "$t/rbdata" && "$leanto" init --leanto-path "$root" --name Data --no-build) > "$t/rbdata.out" 2>&1; then fail "leanto init --lang rb --name Data was accepted"; fi
grep -q 'Ruby already has a constant' "$t/rbdata.out" || { cat "$t/rbdata.out"; fail "the --name Data refusal"; }

echo "== init: Python host, through init.sh"
h="$t/py"; mkdir -p "$h"
printf '[project]\nname = "shop"\nversion = "0.1.0"\n' > "$h/pyproject.toml"
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/py.out" 2>&1 || { cat "$t/py.out"; fail "init.sh (py) failed"; }
rendered "$h"
(cd "$h" && python -W error -c '
from logic_gen.logic.api import LineItem, subtotal, discounted
items = (LineItem(sku="a", unit_cents=250, qty=3), LineItem(sku="b", unit_cents=99, qty=1))
assert subtotal(items) == 849
assert discounted(849, 15) == 722 and discounted(10, 200) == 0') || fail "python (py host)"

echo "== init: Python src layout (uv init --package): generated inside the package"
h="$t/pysrc"; mkdir -p "$h/src/shop_app"
printf '[project]\nname = "shop-app"\nversion = "0.1.0"\n\n[project.scripts]\nshop = "shop_app:main"\n\n[tool.ruff]\nline-length = 100\n' > "$h/pyproject.toml"
printf 'def main() -> None:\n    from shop_app.logic_gen.logic.api import subtotal\n    print(subtotal(()))\n' > "$h/src/shop_app/__init__.py"
(cd "$h" && "$leanto" init --build --leanto-path "$root") > "$t/pysrc.out" 2>&1 || { cat "$t/pysrc.out"; fail "leanto init (py src layout) failed"; }
grep -qxF 'py = "../src/shop_app/logic_gen"' "$h/logic/leanto.toml" || { cat "$h/logic/leanto.toml"; fail "py src layout: leanto.toml"; }
grep -qF 'from shop_app.logic_gen.logic.api import LineItem, subtotal, discounted' "$t/pysrc.out" \
  || grep -qF 'from shop_app.logic_gen.logic.api import subtotal, discounted, LineItem' "$t/pysrc.out" || { cat "$t/pysrc.out"; fail "py src layout: the import hint"; }
grep -qF 'extend-exclude = ["src/shop_app/logic_gen"] # generated by leanto' "$h/pyproject.toml" || { cat "$h/pyproject.toml"; fail "ruff: no extend-exclude"; }
[ "$(sed -n '/^\[tool.ruff\]/{n;p}' "$h/pyproject.toml")" = 'extend-exclude = ["src/shop_app/logic_gen"] # generated by leanto' ] || fail "ruff: not in [tool.ruff]"
rendered "$h"
[ "$(cd "$h" && PYTHONPATH=src python -W error -c 'import shop_app; shop_app.main()')" = 0 ] || fail "py src layout: the package imports the generated code"
echo "== init: --out moves everything; later runs remember it; the hint names the user's functions"
sed -i 's/^end Logic$/@[leanto] def doubled (n : Nat) : Nat := 2 * n\n\nend Logic/' "$h/logic/Logic/Api.lean"
sed -i 's|^end Logic.Spec$|/-- `doubled` is at least its input. -/\ndef doubled_ge : Prop :=\n  ∀ n, n ≤ doubled n\n\nend Logic.Spec|' "$h/logic/Logic/Spec.lean"
sed -i 's|^end Logic$|theorem doubled_ge : Spec.doubled_ge := by\n  intro n\n  simp only [doubled]\n  omega\n\nend Logic|' "$h/logic/Logic/Proof.lean"
(cd "$h/logic" && lake exe leanto init --build --out src/shop_app/rules) > "$t/pymove.out" 2>&1 || { cat "$t/pymove.out"; fail "init --out (py)"; }
for f in bin/logic .github/workflows/logic.yml AGENTS.md CLAUDE.md .gitattributes pyproject.toml; do
  grep -q 'src/shop_app/rules' "$h/$f" || { cat "$t/pymove.out"; fail "init --out: $f does not name the new output"; }
  if grep -q 'logic_gen' "$h/$f"; then cat "$h/$f"; fail "init --out: $f still names the old output"; fi
done
if grep -E '^  (kept|replaced) ' "$t/pymove.out"; then fail "init --out kept or replaced files (above)"; fi
grep -q '^  yours     logic/Logic/Api.lean' "$t/pymove.out" || { cat "$t/pymove.out"; fail "init --out: Api.lean"; }
grep -q 'doubled' "$h/logic/Logic/Api.lean" || fail "init --out changed Api.lean"
grep -qE 'from shop_app.rules.logic.api import .*doubled' "$t/pymove.out" || { cat "$t/pymove.out"; fail "the hint does not name the user's function"; }
(cd "$h" && PYTHONPATH=src python -W error -c 'from shop_app.rules.logic.api import doubled; assert doubled(21) == doubled(20) + 2') || fail "py: the moved output"
before=$(tree "$h")
(cd "$h/logic" && lake exe leanto init --no-build) > "$t/pymove2.out" 2>&1 || { cat "$t/pymove2.out"; fail "init after --out"; }
[ "$before" = "$(tree "$h")" ] || fail "init after --out changed files (it forgot --out?)"

fi
if [ "$part" != a ]; then

echo "== init: Java host (Maven): src/generated/java, --package from the groupId, the pom wired"
h="$t/java"; mkdir -p "$h/src/main/java/com/acme/shop"
cat > "$h/pom.xml" <<'EOF'
<project>
  <modelVersion>4.0.0</modelVersion>
  <parent>
    <groupId>org.example.parent</groupId>
    <artifactId>parent</artifactId>
    <version>1</version>
  </parent>
  <groupId>com.acme</groupId>
  <artifactId>shop</artifactId>
  <version>0.1.0</version>
  <dependencies>
    <dependency><groupId>junit</groupId><artifactId>junit</artifactId><version>4.13.2</version></dependency>
  </dependencies>
  <build>
    <pluginManagement>
      <plugins>
        <plugin><artifactId>maven-surefire-plugin</artifactId><version>3.5.2</version></plugin>
      </plugins>
    </pluginManagement>
    <plugins>
      <plugin><artifactId>maven-compiler-plugin</artifactId><version>3.13.0</version></plugin>
    </plugins>
  </build>
</project>
EOF
cat > "$h/src/main/java/com/acme/shop/Main.java" <<'EOF'
package com.acme.shop;

import com.acme.logic.Api;
import java.math.BigInteger;

public final class Main {
  public static void main(String[] args) {
    System.out.println(Api.discounted(BigInteger.valueOf(849), BigInteger.valueOf(15)));
  }
}
EOF
(cd "$h" && "$leanto" init --build --leanto-path "$root") > "$t/java.out" 2>&1 || { cat "$t/java.out"; fail "leanto init (java) failed"; }
grep -qF 'run gen exe leanto --root "$dir" models update "$@" ;;' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (java)"; }
grep -q '^package = "com.acme"$' "$h/logic/leanto.toml" || { cat "$h/logic/leanto.toml"; fail "leanto.toml: java package"; }
grep -q '^src/generated/java/\*\* linguist-generated$' "$h/.gitattributes" || fail "java: .gitattributes"
if grep -q 'Never edit `src/main/java\|src/main/java/\*\*\|diff --exit-code -- src/main/java' "$h/AGENTS.md" "$h/.github/workflows/logic.yml" "$h/.gitattributes"; then fail "java: src/main/java marked generated"; fi
# the plugin in <build><plugins>, not in <pluginManagement>
sed -n '/<\/pluginManagement>/,/<\/build>/p' "$h/pom.xml" | grep -q '<source>src/generated/java</source>' || { cat "$h/pom.xml"; fail "pom.xml: no build-helper-maven-plugin in build/plugins"; }
[ "$(grep -c build-helper-maven-plugin "$h/pom.xml")" = 1 ] || fail "pom.xml: build-helper-maven-plugin twice"
rendered "$h"
(cd "$h" && find src -name '*.java' > "$t/java.srcs" && javac --release 21 -Xlint:all -Werror -d "$t/java-classes" @"$t/java.srcs") || fail "javac (java host)"
[ "$(java -cp "$t/java-classes" com.acme.shop.Main)" = "$(cd "$h" && bin/logic eval 'discounted 849 15' | tr -d '"')" ] || fail "java: generated code differs from Lean (eval)"
# the example that init prints compiles, and prints Lean's answer
mkdir -p "$t/java-example"; sed -n '/^     import /,/^     }$/p' "$t/java.out" | sed 's/^     //' > "$t/java-example/Main.java"
grep -q 'class Main' "$t/java-example/Main.java" || { cat "$t/java.out"; fail "java: init printed no example"; }
javac --release 21 -Xlint:all -Werror -sourcepath "$h/src/generated/java" -d "$t/java-example" "$t/java-example/Main.java" || { cat "$t/java-example/Main.java"; fail "java: the example that init prints doesn't compile"; }
want=$(cd "$h" && bin/logic eval 'discounted (subtotal #[⟨"a", 250, 3⟩, ⟨"b", 99, 1⟩]) 10' | tr -d '"')
[ -n "$want" ] && [ "$(java -cp "$t/java-example" Main)" = "$want" ] || fail "java: the example that init prints gives another answer than Lean"
# Gradle: sourceSets
h="$t/gradle"; mkdir -p "$h"
printf 'plugins { id("java") }\ngroup = "org.shop"\n' > "$h/build.gradle.kts"
(cd "$h" && "$leanto" init --leanto-path "$root" --no-build) > "$t/gradle.out" 2>&1 || { cat "$t/gradle.out"; fail "leanto init (gradle) failed"; }
grep -qxF 'sourceSets["main"].java.srcDir("src/generated/java") // generated by leanto from logic/' "$h/build.gradle.kts" || { cat "$h/build.gradle.kts"; fail "build.gradle.kts: no sourceSets"; }
grep -q '^package = "org.shop"$' "$h/logic/leanto.toml" || { cat "$h/logic/leanto.toml"; fail "gradle: package from group in leanto.toml"; }

echo "== init: Go host, through init.sh (the packages join the host's module)"
h="$t/go"; mkdir -p "$h/cmd/shop"
printf 'module example.com/shop\n\ngo 1.24\n' > "$h/go.mod"
cat > "$h/cmd/shop/main.go" <<'EOF'
package main

import (
	"fmt"

	"example.com/shop/gen/logic/logic/api"
	"example.com/shop/gen/logic/rt"
)

func main() {
	items := []api.LineItem{{Sku: "a", UnitCents: rt.NatOf(250), Qty: rt.NatOf(3)}, {Sku: "b", UnitCents: rt.NatOf(99), Qty: rt.NatOf(1)}}
	s := api.Subtotal(items)
	fmt.Println(s, api.Discounted(s, rt.NatOf(15)), api.Discounted(rt.NatOf(10), rt.NatOf(200)))
}
EOF
(cd "$h" && sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/go.out" 2>&1 || { cat "$t/go.out"; fail "init.sh (go) failed"; }
grep -qF 'run gen exe leanto --root "$dir" models update' "$h/bin/logic" \
  || { cat "$h/bin/logic"; fail "bin/logic (go): not models update"; }
grep -q '^go-module = "example.com/shop/gen/logic"$' "$h/logic/leanto.toml" && grep -q '^no-go-mod = true$' "$h/logic/leanto.toml" \
  || { cat "$h/logic/leanto.toml"; fail "leanto.toml: go module settings"; }
[ ! -e "$h/gen/logic/go.mod" ] || fail "go: a nested go.mod in gen/logic"
grep -qF 'import "example.com/shop/gen/logic/logic/api"' "$t/go.out" || { cat "$t/go.out"; fail "go: the import hint"; }
if grep -q -- '-replace\|add .replace' "$t/go.out"; then fail "go: a replace hint in the default layout"; fi
grep -qF 'Import `"example.com/shop/gen/logic/logic/api"`' "$h/AGENTS.md" || fail "go: the agents block's import path"
rendered "$h"
# ./... covers the generated packages: go list, build and vet see them
(cd "$h" && go list ./...) > "$t/go.list" || fail "go list (go host)"
grep -qx 'example.com/shop/gen/logic/logic/api' "$t/go.list" && grep -qx 'example.com/shop/gen/logic/rt' "$t/go.list" \
  || { cat "$t/go.list"; fail "go: ./... does not hold the generated packages"; }
(cd "$h" && go build ./... && go vet ./...) || fail "go build/vet ./... (go host)"
[ "$(cd "$h" && go run ./cmd/shop)" = "849 722 0" ] || fail "go run (go host)"
(cd "$h" && bin/logic check) > /dev/null || fail "bin/logic check (go host)"

echo "== init: Go, a module of its own (--go-module), and an old go version"
h="$t/gomod"; mkdir -p "$h/cmd/shop"
printf 'module example.com/shop\n\ngo 1.24\n' > "$h/go.mod"
sed 's|example.com/shop/gen/logic/|logic/|' "$t/go/cmd/shop/main.go" > "$h/cmd/shop/main.go"
(cd "$h" && "$leanto" init --build --leanto-path "$root" --go-module logic) > "$t/gomod.out" 2>&1 || { cat "$t/gomod.out"; fail "leanto init --go-module failed"; }
grep -qF 'run gen exe leanto --root "$dir" models update "$@" ;;' "$h/bin/logic" || { cat "$h/bin/logic"; fail "bin/logic (--go-module logic)"; }
grep -q '^go-module = "logic"$' "$h/logic/leanto.toml" || { cat "$h/logic/leanto.toml"; fail "leanto.toml: --go-module"; }
grep -qF '`go mod edit -require=logic@v0.0.0 -replace=logic=./gen/logic`' "$t/gomod.out" || { cat "$t/gomod.out"; fail "--go-module: the require/replace hint"; }
(cd "$h" && go mod edit -require=logic@v0.0.0 -replace=logic=./gen/logic && go build ./... && go vet ./...) || fail "go build (--go-module host)"
[ "$(cd "$h" && go run ./cmd/shop)" = "849 722 0" ] || fail "go run (--go-module host)"
# moving to the default layout (this
# project remembers --go-module: forget it too)
rm "$h/bin/logic" "$h/logic/.leanto-init.json" "$h/logic/leanto.toml"
(cd "$h/logic" && lake exe leanto init --no-build) > "$t/gomove.out" 2>&1 || { cat "$t/gomove.out"; fail "init (moving to the host's module)"; }
(cd "$h" && bin/logic gen) > "$t/gomove-gen.out" 2>&1 || { cat "$t/gomove-gen.out"; fail "bin/logic gen (moving to the host's module)"; }
[ ! -e "$h/gen/logic/go.mod" ] || fail "go: gen kept the old gen/logic/go.mod"
(cd "$h" && go mod edit -droprequire=logic -dropreplace=logic \
  && sed -i 's|"logic/|"example.com/shop/gen/logic/|' cmd/shop/main.go && go build ./... && go vet ./...) || fail "go build (moved to the host's module)"
cmp "$h/cmd/shop/main.go" "$t/go/cmd/shop/main.go" || fail "go: the moved imports"
h="$t/goold"; mkdir -p "$h"
printf 'module "example.com/old" // comment\n\ngo 1.21.4\n' > "$h/go.mod"
(cd "$h" && "$leanto" init --leanto-path "$root" --no-build --out internal/rules/) > "$t/goold.out" 2>&1 || { cat "$t/goold.out"; fail "leanto init (go 1.21) failed"; }
grep -q '^go-module = "example.com/old/internal/rules"$' "$h/logic/leanto.toml" && grep -q '^no-go-mod = true$' "$h/logic/leanto.toml" || { cat "$h/logic/leanto.toml"; fail "leanto.toml (--out internal/rules)"; }
grep -qF 'go.mod says go 1.21.4, and the generated code needs go 1.24 or later: run `go mod edit -go=1.24`' "$t/goold.out" || { cat "$t/goold.out"; fail "no go-version hint"; }
if (cd "$h" && "$leanto" init --leanto-path "$root" --no-build --out ../elsewhere) > "$t/goout.out" 2>&1; then fail "--out outside the Go module was accepted"; fi
grep -q 'is not inside go.mod' "$t/goout.out" || { cat "$t/goout.out"; fail "the --out ../elsewhere refusal"; }

echo "== init: init.sh's hint about old leantos, only for one without init"
# stand-in lakes (init.sh puts $ELAN_HOME/bin first on PATH): one whose
# leanto predates init (general usage), one with init
fakes="$t/fakelake"; mkdir -p "$fakes/old/bin" "$fakes/new/bin" "$t/hint"
lv=$(sed -n 's/.*v//p' lean-toolchain)
printf '#!/bin/sh\ncase "$*" in *--version*) echo "Lake version 5.0.0 (Lean version %s)";; *) echo "usage: leanto [--root <dir>] <command>" >&2; exit 2;; esac\n' "$lv" > "$fakes/old/bin/lake"
printf '#!/bin/sh\ncase "$*" in *--version*) echo "Lake version 5.0.0 (Lean version %s)";; *--help*) echo "usage: leanto init [options]";; *) echo "leanto init: no package.json, ... go.mod ...: pass --lang" >&2; exit 2;; esac\n' "$lv" > "$fakes/new/bin/lake"
chmod +x "$fakes/old/bin/lake" "$fakes/new/bin/lake"
hint() { # hint <old|new> <init.sh options>: init.sh's output (it must fail)
  k=$1; shift; rm -rf "$t/hint/logic"
  if (cd "$t/hint" && ELAN_HOME="$fakes/$k" sh "$root/init.sh" --yes --build "$@") > "$t/hint.out" 2>&1; then fail "init.sh with a failing leanto succeeded"; fi
}
hint old --ref v0.1.0
grep -q 'leanto v0.1.0 predates leanto init: try --ref main' "$t/hint.out" || { cat "$t/hint.out"; fail "init.sh: no hint for a leanto without init"; }
hint old --ref main
if grep -q predates "$t/hint.out"; then fail "init.sh: the hint with --ref main"; fi
hint new --ref v0.1.0
if grep -q predates "$t/hint.out"; then fail "init.sh: the hint for a leanto that has init"; fi
grep -q 'pass --lang' "$t/hint.out" || { cat "$t/hint.out"; fail "init.sh: leanto's own error is not shown"; }

echo "== init: --ref main is pinned to the commit main names"
repo="$t/leanto-git"; mkdir -p "$repo"
(cd "$repo" && git init -q -b main && printf 'name = "leanto"\n' > lakefile.toml && git add . \
  && git -c user.name=t -c user.email=t@t commit -q -m one) || fail "a git repository for --ref"
sha=$(cd "$repo" && git rev-parse HEAD)
mkdir -p "$t/pin" "$t/pin2"; echo '{}' > "$t/pin/package.json"; echo '{}' > "$t/pin2/package.json"
(cd "$t/pin" && LEANTO_GIT_URL="file://$repo" ELAN_HOME="$fakes/new" sh "$root/init.sh" --yes --build --ref main) > "$t/pin.out" 2>&1 || true
grep -qx "rev = \"$sha\"" "$t/pin/logic/lakefile.toml" || { cat "$t/pin.out" "$t/pin/logic/lakefile.toml"; fail "init.sh --ref main: not pinned"; }
grep -q 'lake update leanto' "$t/pin/logic/lakefile.toml" || fail "init.sh --ref main: no update hint"
(cd "$t/pin2" && LEANTO_GIT_URL="file://$repo" "$leanto" init --ref main --no-build) > "$t/pin2.out" 2>&1 || { cat "$t/pin2.out"; fail "leanto init --ref main"; }
head -9 "$t/pin2/logic/lakefile.toml" | grep -v '^defaultTargets' > "$t/pin2.head"
cmp "$t/pin2.head" "$t/pin/logic/lakefile.toml" || fail "init.sh and leanto init pin differently"
(cd "$t/pin" && LEANTO_GIT_URL="file://$repo" ELAN_HOME="$fakes/new" sh "$root/init.sh" --yes --build --ref v0.3.0) > "$t/pin.out" 2>&1 || true
grep -qx "rev = \"$sha\"" "$t/pin/logic/lakefile.toml" || fail "init.sh rewrote an existing lakefile"
rm -rf "$t/pin/logic"
(cd "$t/pin" && LEANTO_GIT_URL="file://$repo" ELAN_HOME="$fakes/new" sh "$root/init.sh" --yes --build --ref v0.3.0) > "$t/pin.out" 2>&1 || true
grep -qx 'rev = "v0.3.0"' "$t/pin/logic/lakefile.toml" || fail "init.sh pinned a tag"

fi
if [ "$part" != b ]; then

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
import { subtotal } from "./logic/Logic/Api";
export const total: bigint = subtotal([]);
EOF
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/bin.out" 2>&1 || { cat "$t/bin.out"; fail "leanto init (binary) failed"; }
cmp "$h/logic/lakefile.toml" "$t/ts/logic/lakefile.toml" || fail "init.sh and leanto init write different lakefiles"
grep -q '^ts-imports = "bare"$' "$h/logic/leanto.toml" || fail "bundler tsconfig: ts-imports bare in leanto.toml"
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
import { subtotal, discounted } from "./logic/Logic/Api.ts";
export const total: bigint = discounted(subtotal([{ sku: "a", unitCents: 250n, qty: 3n }]), 10n);
EOF
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/notsconfig.out" 2>&1 || { cat "$t/notsconfig.out"; fail "leanto init (no tsconfig) failed"; }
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
# init.sh installing elan: a local pinned-format tarball (via the
# LEANTO_ELAN_TARBALL/SUM overrides it shares with bootstrap.sh) whose
# installer puts the image's lake in ~/.elan/bin; no network involved
home2="$t/home2"; mkdir -p "$home2" "$t/elan/src"
cat > "$t/elan/src/elan-init" <<'EOF'
#!/bin/sh
set -eu
eh=${ELAN_HOME:-$HOME/.elan}
mkdir -p "$eh/bin"
cat > "$eh/bin/lake" <<'LAKE'
#!/bin/sh
ELAN_HOME=/elan exec /elan/bin/lake "$@"
LAKE
chmod +x "$eh/bin/lake"
EOF
chmod +x "$t/elan/src/elan-init"
tar -czf "$t/elan.tar.gz" -C "$t/elan/src" elan-init
elan_sum=$(shasum -a 256 "$t/elan.tar.gz" | cut -d' ' -f1)
echo '{}' > "$t/elan/package.json"
(cd "$t/elan" && env -u ELAN_HOME HOME="$home2" PATH="$nolake" LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$elan_sum" sh "$root/init.sh" --yes --leanto-path "$root" --no-build) > "$t/elan.out" 2>&1 \
  || { cat "$t/elan.out"; fail "init.sh installing elan failed"; }
[ -x "$home2/.elan/bin/lake" ] || { cat "$t/elan.out"; fail "the stand-in elan installer did not run"; }
grep -q 'add .*\.elan/bin to PATH' "$t/elan.out" || { cat "$t/elan.out"; fail "init.sh: no add-to-PATH hint after installing elan"; }
if grep -q 'add .*\.elan/bin to PATH' "$t/ts.out"; then fail "init.sh: the add-to-PATH hint without installing elan"; fi
# init.sh with elan present but the toolchain missing: install only the
# toolchain (a bogus tarball path proves elan-init never runs)
fakeelan="$t/fake-elan"; mkdir -p "$fakeelan/bin" "$t/tconly"
lv=$(sed -n 's/.*v//p' lean-toolchain)
printf '#!/bin/sh\nif [ -f "$ELAN_HOME/toolchain-downloaded" ]; then echo "leanprover/lean4:v%s"; fi\n' "$lv" > "$fakeelan/bin/elan"
printf '#!/bin/sh\nif [ "${1:-}" = "--version" ] && [ -n "${ELAN_TOOLCHAIN:-}" ]; then : > "$ELAN_HOME/toolchain-downloaded"; fi\nELAN_HOME=/elan exec /elan/bin/lake "$@"\n' > "$fakeelan/bin/lake"
chmod +x "$fakeelan/bin/elan" "$fakeelan/bin/lake"
echo '{}' > "$t/tconly/package.json"
(cd "$t/tconly" && env ELAN_HOME="$fakeelan" HOME="$home2" PATH="$nolake" LEANTO_ELAN_TARBALL=/nonexistent/elan.tar.gz sh "$root/init.sh" --yes --leanto-path "$root" --no-build) > "$t/tconly.out" 2>&1 \
  || { cat "$t/tconly.out"; fail "init.sh with elan present but no toolchain"; }
[ -f "$fakeelan/toolchain-downloaded" ] || fail "init.sh did not install the missing toolchain"
grep -q 'downloading Lean' "$t/tconly.out" || { cat "$t/tconly.out"; fail "init.sh did not say it was downloading only the toolchain"; }
if grep -q 'downloading elan' "$t/tconly.out"; then fail "init.sh reinstalled elan over an existing elan"; fi

fi

echo "init: init.sh (ts, rb, py, go) and leanto init (py src layout, java, gradle): build, gen, check, eval, tsc/node/ruby/python/go/javac, idempotence, --out, --ref pinning ok"
