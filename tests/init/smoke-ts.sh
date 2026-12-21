#!/bin/sh
# Fresh-host smoke test (TypeScript): leanto init (no build), then the
# first generation step its next steps name (npm run logic:gen), then run
# the complete example its next steps show -- extracted verbatim from
# init's output -- and compare with Lean's own answer (logic:eval).
# Run in the dev image via bin/dev (tests/lanes/init.sh runs it in the
# init lane): sh tests/init/smoke-ts.sh
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-smoke-ts-test}"
rm -rf "$t" && mkdir -p "$t/host/src"
fail() { echo "smoke-ts: $*" >&2; exit 1; }
[ -x "$root/.lake/build/bin/leanto" ] || fail "leanto was not built"
h="$t/host"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
(cd "$h" && "$root/.lake/build/bin/leanto" init --leanto-path "$root") > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "leanto init (ts)"; }
grep -q '^  1\. Generate the code: `npm run logic:gen`$' "$t/init.out" \
  || { cat "$t/init.out"; fail "next steps: generation is not step 1"; }
awk '/^     ```/{f=!f; next} f{sub(/^     /,""); print}' "$t/init.out" > "$h/example.ts"
grep -q 'from "./src/logic/Logic/Api.js"' "$h/example.ts" \
  || { cat "$t/init.out" "$h/example.ts"; fail "next steps: example imports the wrong path"; }
(cd "$h" && npm run logic:gen) > "$t/gen.out" 2>&1 || { cat "$t/gen.out"; fail "npm run logic:gen (ts)"; }
(cd "$h" && tsc example.ts --target es2022 --module nodenext --moduleResolution nodenext --strict --outDir build-example) \
  || fail "tsc example.ts"
got=$(cd "$h" && node build-example/example.js | sed 's/n$//') || fail "node example.js"
subjson=$(cd "$h" && npm run -s logic:eval -- 'subtotal #[LineItem.mk "a" 250 3, LineItem.mk "b" 99 1]')
sub=$(printf '%s' "$subjson" | tr -d '"')
wantjson=$(cd "$h" && npm run -s logic:eval -- "discounted $sub 10")
want=$(printf '%s' "$wantjson" | tr -d '"')
[ "$got" = "$want" ] || fail "example printed $got, Lean (logic:eval) says $want"
echo "smoke-ts: init -> logic:gen -> example.ts prints Lean's answer ($want) ok"
