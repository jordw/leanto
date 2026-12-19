#!/bin/sh
# Release acceptance: the whole first-run customer journey in one test,
# with no Lean on PATH and no live downloads (a local fake elan tarball
# wraps the dev image's real elan, as in tests/init/npm.sh):
#   an ordinary TypeScript app -> init.sh -> an agent proposes and
#   proves a requirement in proposals/ -> a human adopts it into Specs/
#   -> generate and run the app -> clone only the committed files to a
#   second machine (fresh home, fresh elan) -> verify with no manual
#   setup -> repeat offline from cache -> break the rule and watch the
#   proof (and plain gen) fail while gen-dev still regenerates.
# Run in the dev image: bin/dev sh tests/init/first-run.sh [<dir>].
set -eu
root=$(pwd)
t="${1:-${TMPDIR:-/tmp}/leanto-init-first-run-test}"
rm -rf "$t" && mkdir -p "$t/home"
fail() { echo "tests/init/first-run: $*" >&2; exit 1; }
[ -x "$root/.lake/build/bin/leanto" ] || fail "leanto was not built"
real_bin=$(dirname "$(command -v lake)")
nopath=$(printf '%s' "$PATH" | tr ':' '\n' | grep -v "^$real_bin\$" | paste -sd: -)

# local fake elan tarball (installer puts wrappers to the real elan in $ELAN_HOME)
mkdir -p "$t/elan-src"
cat > "$t/elan-src/elan-init" <<EOF
#!/bin/sh
set -eu
mkdir -p "\$ELAN_HOME/bin"
for x in lake elan lean; do
  printf '#!/bin/sh\\nELAN_HOME=%s exec %s/%s "\$@"\\n' "$real_bin/.." "$real_bin" "\$x" > "\$ELAN_HOME/bin/\$x"
  chmod +x "\$ELAN_HOME/bin/\$x"
done
EOF
chmod +x "$t/elan-src/elan-init"
tar -czf "$t/elan.tar.gz" -C "$t/elan-src" elan-init
elan_sum=$(shasum -a 256 "$t/elan.tar.gz" | cut -d' ' -f1)
setup_env() { # setup_env <elan_home> <cmd...>: run <cmd> in the consented, mirror-backed environment
  eh=$1; shift
  env HOME="$t/home" ELAN_HOME="$eh" PATH="$nopath" LEANTO_BOOTSTRAP_YES=1 \
    LEANTO_ELAN_TARBALL="$t/elan.tar.gz" LEANTO_ELAN_SUM="$elan_sum" "$@"
}


# Seed an existing (0.7-style) Lean project: fresh hosts now get the model
# convention, and the propose/adopt workflow below is that layout's; init
# keeps an existing project's layout and scripts.
seed_old() { # seed_old <host>: starter rules/specs/proofs from the templates
  mkdir -p "$1/logic/Specs" "$1/logic/Proofs"
  sed -e 's/{{name}}/Logic/g' -e 's/{{lang_name}}/the host language/g' \
      -e 's/{{out}}/gen/g' -e 's/{{nat_type}}/Nat/g' -e 's/{{gen_dev}}/gen-dev/g' \
      -e 's/{{gen}}/gen/g' -e 's/{{check}}/check/g' \
      "$root/templates/Root.lean" > "$1/logic/Logic.lean"
  sed -e 's/{{name}}/Logic/g' -e 's/{{check}}/check/g' \
      "$root/templates/Specs.lean" > "$1/logic/Specs/Logic.lean"
  sed -e 's/{{name}}/Logic/g' -e 's/{{check}}/check/g' -e 's/{{gen_dev}}/gen-dev/g' \
      -e 's/{{gen}}/gen/g' "$root/templates/Proofs.lean" > "$1/logic/Proofs/Logic.lean"
}

echo "== first-run: an ordinary app, no Lean anywhere, init.sh sets it up"
h="$t/shop"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
cat > "$h/src/main.ts" <<'EOF'
import { subtotal, discounted, type LineItem } from "./logic/Logic.js";
const items: readonly LineItem[] = [{ sku: "a", unitCents: 250n, qty: 3n }, { sku: "b", unitCents: 99n, qty: 1n }];
export const total: bigint = discounted(subtotal(items), 10n);
EOF
seed_old "$h"
(cd "$h" && setup_env "$t/elan1" sh "$root/init.sh" --yes --build --leanto-path "$root") > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "init.sh (first run)"; }
run_app() { # run_app <dir>
  (cd "$1" && tsc -p tsconfig.json --noEmit false --outDir build > /dev/null 2>&1 \
    && node --input-type=module -e '
      import assert from "node:assert/strict";
      import { total } from "./build/main.js";
      assert.equal(total, 765n);') || fail "the app does not run ($1)"
  rm -rf "$1/build"
}
run_app "$h"

echo "== first-run: an agent proposes and proves a requirement (still only a draft)"
cat > "$h/logic/proposals/Discount.lean" <<'EOF'
import Logic

namespace Logic.Spec

/-- No discount, no change. -/
def discountAtZero : Prop :=
  ∀ cents, discounted cents 0 = cents

end Logic.Spec
EOF
cat > "$h/logic/Proofs/Discount.lean" <<'EOF'
import proposals.Discount

namespace Logic

theorem discountAtZero : Spec.discountAtZero := by
  intro cents
  simp [discounted]

end Logic
EOF
(cd "$h" && setup_env "$t/elan1" npm run logic:check) > /dev/null 2>&1 \
  || fail "check does not prove the draft"
(cd "$h" && setup_env "$t/elan1" npm run logic:gen) > /dev/null 2>&1 || fail "gen with a proved draft"
if grep -q discountAtZero "$h/src/logic/Logic.ts"; then fail "the draft appears as approved before adoption"; fi
run_app "$h"

echo "== first-run: a human adopts it; generated comments and the app follow"
sed -i 's|^end Logic.Spec$|/-- No discount, no change. -/\ndef discountAtZero : Prop :=\n  ∀ cents, discounted cents 0 = cents\n\nend Logic.Spec|' "$h/logic/Specs/Logic.lean"
rm "$h/logic/proposals/Discount.lean"
sed -i 's|^import proposals.Discount$|import Specs.Logic|' "$h/logic/Proofs/Discount.lean"
specsum=$(cksum < "$h/logic/Specs/Logic.lean")
(cd "$h" && setup_env "$t/elan1" npm run logic:check && setup_env "$t/elan1" npm run logic:gen) > /dev/null 2>&1 \
  || fail "check/gen after adoption"
grep -q 'proved: Logic.Spec.discountAtZero (Specs/Logic.lean' "$h/src/logic/Logic.ts" \
  || fail "the adopted spec is not listed as proved in the generated comments"
run_app "$h"

echo "== first-run: clone only the committed files to a second machine; first command verifies"
clone="$t/clone"; mkdir -p "$clone"
(cd "$h" && find . -path './logic/.lake' -prune -o -path './node_modules' -prune -o -type f -print | while IFS= read -r f; do
  mkdir -p "$clone/$(dirname "$f")"; cp "$f" "$clone/$f"
done)
(cd "$clone" && setup_env "$t/elan2" npm run logic:check) > "$t/clone.out" 2>&1 \
  || { cat "$t/clone.out"; fail "first command in the clone (fresh elan home)"; }
run_app "$clone"

echo "== first-run: cached and offline, everything still works and eval stdout is clean"
mkdir -p "$t/nocurl"
printf '#!/bin/sh\nexit 99\n' > "$t/nocurl/curl"; chmod +x "$t/nocurl/curl"
(cd "$clone" && env HOME="$t/home" ELAN_HOME="$t/elan2" PATH="$t/nocurl:$nopath" npm run logic:check \
  && env HOME="$t/home" ELAN_HOME="$t/elan2" PATH="$t/nocurl:$nopath" npm run logic:gen) > /dev/null 2>&1 \
  || fail "offline check/gen in the clone"
evalout=$(cd "$clone" && env HOME="$t/home" ELAN_HOME="$t/elan2" PATH="$t/nocurl:$nopath" npm run -s logic:eval -- 'discounted 849 15' 2>/dev/null) \
  || fail "offline eval in the clone"
[ "$evalout" = '"722"' ] || fail "eval stdout is '$evalout', expected clean JSON \"722\""

echo "== first-run: a regression breaks the proof (and gen); gen-dev repairs; the spec never moves"
cp "$clone/logic/Logic.lean" "$t/Logic.lean.bak"
sed -i 's|cents - cents \* min percent 100 / 100|cents + cents * min percent 100 / 100|' "$clone/logic/Logic.lean"
if (cd "$clone" && setup_env "$t/elan2" npm run logic:check) > /dev/null 2>&1; then fail "check passed on a broken proof"; fi
if (cd "$clone" && setup_env "$t/elan2" npm run logic:gen) > /dev/null 2>&1; then fail "gen passed on a broken proof"; fi
(cd "$clone" && setup_env "$t/elan2" npm run logic:gen-dev) > /dev/null 2>&1 \
  || fail "gen-dev blocked while the proof is broken"
[ "$specsum" = "$(cksum < "$clone/logic/Specs/Logic.lean")" ] || fail "the approved spec changed during repair"
cp "$t/Logic.lean.bak" "$clone/logic/Logic.lean"
(cd "$clone" && setup_env "$t/elan2" npm run logic:gen && setup_env "$t/elan2" npm run logic:check) > /dev/null 2>&1 \
  || fail "gen/check after restoring the rule"
run_app "$clone"

echo "first-run: init -> propose/prove -> adopt -> run -> clone -> offline -> regression ok"
