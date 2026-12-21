#!/bin/sh
# Fresh-host smoke test (Python): leanto init (no build), then the first
# generation step its next steps name (bin/logic gen), then run the
# complete example its next steps show -- extracted verbatim from init's
# output -- and compare with Lean's own answer (bin/logic eval).
# Run in the dev image via bin/dev (tests/lanes/init.sh runs it in the
# init lane): sh tests/init/smoke-py.sh
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-smoke-py-test}"
rm -rf "$t" && mkdir -p "$t/host"
fail() { echo "smoke-py: $*" >&2; exit 1; }
[ -x "$root/.lake/build/bin/leanto" ] || fail "leanto was not built"
h="$t/host"
printf '[project]\nname = "shop"\nversion = "0.1.0"\n' > "$h/pyproject.toml"
(cd "$h" && "$root/.lake/build/bin/leanto" init --leanto-path "$root") > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "leanto init (py)"; }
# the first step the next steps name is generation, before any check step
grep -q '^  1\. Generate the code: `bin/logic gen`$' "$t/init.out" \
  || { cat "$t/init.out"; fail "next steps: generation is not step 1"; }
# the complete example, verbatim from the next steps ("example.py at the
# project root" -- an Array argument passed as a tuple)
awk '/^     ```/{f=!f; next} f{sub(/^     /,""); print}' "$t/init.out" > "$h/example.py"
grep -q 'items = (LineItem(sku="a", unit_cents=250, qty=3), LineItem(sku="b", unit_cents=99, qty=1))' "$h/example.py" \
  || { cat "$t/init.out" "$h/example.py"; fail "next steps: no tuple example for the Array argument"; }
(cd "$h" && bin/logic gen) > "$t/gen.out" 2>&1 || { cat "$t/gen.out"; fail "bin/logic gen (py)"; }
got=$(cd "$h" && python example.py) || fail "python example.py"
subjson=$(cd "$h" && bin/logic eval 'subtotal #[LineItem.mk "a" 250 3, LineItem.mk "b" 99 1]')
sub=$(printf '%s' "$subjson" | tr -d '"')
wantjson=$(cd "$h" && bin/logic eval "discounted $sub 10")
want=$(printf '%s' "$wantjson" | tr -d '"')
[ "$got" = "$want" ] || fail "example printed $got, Lean (bin/logic eval) says $want"
echo "smoke-py: init -> bin/logic gen -> example.py prints Lean's answer ($want) ok"
