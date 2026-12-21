#!/bin/sh
# Fresh-host smoke test (Go): leanto init (no build), then the first
# generation step its next steps name (bin/logic gen), then run the
# complete example its next steps show -- extracted verbatim from init's
# output -- and compare with Lean's own answer (bin/logic eval).
# Run in the dev image via bin/dev (tests/lanes/init.sh runs it in the
# init lane): sh tests/init/smoke-go.sh
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-smoke-go-test}"
rm -rf "$t" && mkdir -p "$t/host/cmd/shop"
fail() { echo "smoke-go: $*" >&2; exit 1; }
[ -x "$root/.lake/build/bin/leanto" ] || fail "leanto was not built"
h="$t/host"
printf 'module example.com/shop\n\ngo 1.23\n' > "$h/go.mod"
(cd "$h" && "$root/.lake/build/bin/leanto" init --leanto-path "$root") > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "leanto init (go)"; }
grep -q '^  1\. Generate the code: `bin/logic gen`$' "$t/init.out" \
  || { cat "$t/init.out"; fail "next steps: generation is not step 1"; }
awk '/^     ```/{f=!f; next} f{sub(/^     /,""); print}' "$t/init.out" > "$h/cmd/shop/main.go"
grep -q 'import "example.com/shop/gen/logic/logic/api"' "$h/cmd/shop/main.go" \
  || { cat "$t/init.out" "$h/cmd/shop/main.go"; fail "next steps: example imports the wrong path"; }
(cd "$h" && bin/logic gen) > "$t/gen.out" 2>&1 || { cat "$t/gen.out"; fail "bin/logic gen (go)"; }
got=$(cd "$h" && go run ./cmd/shop) || fail "go run ./cmd/shop"
subjson=$(cd "$h" && bin/logic eval 'subtotal #[LineItem.mk "a" 250 3, LineItem.mk "b" 99 1]')
sub=$(printf '%s' "$subjson" | tr -d '"')
wantjson=$(cd "$h" && bin/logic eval "discounted $sub 10")
want=$(printf '%s' "$wantjson" | tr -d '"')
[ "$got" = "$want" ] || fail "example printed $got, Lean (bin/logic eval) says $want"
echo "smoke-go: init -> bin/logic gen -> cmd/shop prints Lean's answer ($want) ok"
