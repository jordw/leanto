#!/bin/bash
# The model convention end to end on tests/models/convention (three models:
# Alpha depends on Beta's API (in TypeScript and Rust: a dependency's doc
# comments differ when it is generated with its own proofs), Beta has a type in a file with no functions
# and a constant export, Alpha/Beta have joint proofs, per-model targets,
# Legacy's require-spec lowered with a reason): `models update` then
# `models check` pass, update is idempotent, and check refuses, naming the
# model: a stale schema, hand-edited generated code, a broken proof, a
# function with no spec, an export outside its namespace, a missing
# lean_lib, and require-spec lowered without a reason. `model new` makes a
# model that passes. The fixture is copied to scratch and its leanto
# requirement pointed at this checkout.
#   bash tests/models/convention.sh <scratch> [update|<case>]   (tests/lanes/models.sh, in /work)
# `update` comes first; the cases (convention_cases, below) then each work on
# a copy of what it left, so that they can run side by side. Default: all.
set -uo pipefail
base="${1:?usage: bash tests/models/convention.sh <scratch>}"
. tests/lanes/lib.sh
root="$PWD"
src="$root/tests/models/convention"
part="${2:-all}"
convention_cases="stale-schema edited-code broken-proof no-spec outside-namespace no-lean-lib no-reason model-new no-toml"
d="$base/convention"
if [ "$part" = all ]; then
  bash "$0" "$base" update || exit 1
  st=0; for c in $convention_cases; do bash "$0" "$base" "$c" || st=1; done; exit $st
fi
if [ "$part" != update ]; then
  case " $convention_cases " in *" $part "*) ;; *) echo "FAIL: no case '$part'"; exit 1 ;; esac
  rm -rf "$d/$part"; mkdir -p "$d/$part/backups"; cp -a "$d/work" "$d/$part/work"; d="$d/$part"
else rm -rf "$d"; mkdir -p "$d/backups"; fi
w="$d/work"
if [ "$part" = update ]; then
mkdir -p "$w"
cp -R "$src/." "$w/"
# the fixture's lakefile requires leanto by a path relative to its place in
# the tree; the copy is elsewhere, so point it at this checkout
sed -i "s|path = \"../../..\"|path = \"$root\"|" "$w/lakefile.toml"
grep -q "path = \"$root\"" "$w/lakefile.toml" || { echo "FAIL: lakefile path rewrite"; exit 1; }
fi
log="$d/log"
fails=0
bad() { echo "FAIL: $*"; fails=1; }
ok() { echo "ok: $*"; }
models() { (cd "$w" && lake exe leanto models "$@" ) > "$log" 2>&1; }
expect_ok() { local label="$1"; shift; if "$@" >>"$log" 2>&1; then ok "$label"; else bad "$label (log below)"; cat "$log"; fi; }
expect_fail() {
  local label="$1"; shift
  if models check; then bad "$label: check passed"; return; fi
  local p
  for p in "$@"; do
    if ! grep -q "$p" "$log"; then bad "$label: refusal does not mention '$p'"; cat "$log"; return; fi
  done
  ok "$label refused, naming what is wrong"
}
backup() { cp "$w/$1" "$d/backups/$(echo "$1" | tr / _)"; }
restore() { cp "$d/backups/$(echo "$1" | tr / _)" "$w/$1"; }

if [ "$part" = update ]; then
step "convention: update, check, idempotence, list"
if models update && grep -q "model Alpha" "$log" && grep -q "model Beta" "$log"; then ok "models update"; else bad "models update"; cat "$log"; fi
tree() { (cd "$w" && find . -path ./.lake -prune -o -type f -print | LC_ALL=C sort | xargs cksum); }
before=$(tree)
if models update; then ok "second update"; else bad "second update"; cat "$log"; fi
[ "$before" = "$(tree)" ] || bad "update is not idempotent"
if models check; then ok "models check passes after update"; else bad "models check after update"; cat "$log"; fi
grep -qx 'name = "api"' "$w/gen/rs/Cargo.toml" || bad "the crate of several models is not named api"
# (one that has a name, as of when it held a single model, keeps it)
sed -i 's/^name = "api"$/name = "billing"/' "$w/gen/rs/Cargo.toml"
if models update && grep -qx 'name = "billing"' "$w/gen/rs/Cargo.toml" && models check; then ok "a crate keeps its name"; else bad "a crate keeps its name"; cat "$log"; fi
sed -i 's/^name = "billing"$/name = "api"/' "$w/gen/rs/Cargo.toml"
if models check Alpha && grep -q "model Beta" "$log"; then ok "checking Alpha also checks its dependency Beta"; else bad "subset check"; cat "$log"; fi
if (cd "$w" && lake exe leanto models) > "$log" 2>&1 \
  && grep -q "prefix: App" "$log" && grep -q "depends on: Beta" "$log" \
  && grep -q "require-spec: any (reason:" "$log"; then ok "models lists models, dependencies, targets, levels and reasons"
else bad "models list"; cat "$log"; fi
fi

if [ "$part" = stale-schema ]; then
step "convention: a stale committed schema"
backup Beta/schema.json
sed -i 's/App.Beta.total/App.Beta.totals/' "$w/Beta/schema.json"
expect_fail "stale schema" "Beta" "schema"
restore Beta/schema.json
fi

if [ "$part" = edited-code ]; then
step "convention: hand-edited generated code"
backup gen/ts/Beta/Api.ts
echo "export const handEdit = 1;" >> "$w/gen/ts/Beta/Api.ts"
expect_fail "hand-edited generated code" "Beta" "generated code"
restore gen/ts/Beta/Api.ts
fi

if [ "$part" = broken-proof ]; then
step "convention: a broken proof"
backup Beta/Proof.lean
printf '\ntheorem App.Beta.broken : False := by omega\n' >> "$w/Beta/Proof.lean"
expect_fail "broken proof" "Beta/Proof.lean" "build"
restore Beta/Proof.lean
fi

if [ "$part" = no-spec ]; then
step "convention: a function with no spec"
backup Beta/Spec.lean; backup Beta/Proof.lean
python - "$w" <<'PY'
import pathlib, sys
w = pathlib.Path(sys.argv[1])
spec = w / "Beta/Spec.lean"
s = spec.read_text()
block = "/-- `bumped` keeps the votes. -/\ndef bumped_votes : Prop :=\n  \u2200 b : App.Beta.Ballot, (App.Beta.bumped b).votes = b.votes\n\n"
assert block in s
spec.write_text(s.replace(block, ""))
proof = w / "Beta/Proof.lean"
s = proof.read_text()
block = "theorem bumped_votes : Spec.bumped_votes := by\n  intro b\n  simp [bumped]\n\n"
assert block in s
proof.write_text(s.replace(block, ""))
PY
expect_fail "function without a spec" "bumped" "Beta/Spec.lean"
restore Beta/Spec.lean; restore Beta/Proof.lean
fi

if [ "$part" = outside-namespace ]; then
step "convention: an export outside its namespace"
backup Alpha/Api.lean
cat >> "$w/Alpha/Api.lean" <<'EOF'

namespace App.Other

@[leanto] def stray (n : Nat) : Nat := n

end App.Other
EOF
expect_fail "export outside namespace" "stray" "App.Alpha"
restore Alpha/Api.lean
fi

if [ "$part" = no-lean-lib ]; then
step "convention: a missing lean_lib"
backup lakefile.toml
python - "$w/lakefile.toml" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
blocks = p.read_text().split("[[lean_lib]]")
p.write_text(blocks[0] + "".join("[[lean_lib]]" + b for b in blocks[1:] if 'name = "Beta"' not in b))
PY
expect_fail "missing lean_lib" "Beta" "lean_lib" "\[\[lean_lib\]\]"
restore lakefile.toml
fi

if [ "$part" = no-reason ]; then
step "convention: require-spec lowered without a reason"
backup leanto.toml
sed -i '/^reason = /d' "$w/leanto.toml"
expect_fail "lowered require-spec without reason" "Legacy" "reason"
restore leanto.toml
fi

if [ "$part" = model-new ]; then
step "convention: model new"
if (cd "$w" && lake exe leanto model new Widget) > "$log" 2>&1 \
  && [ -f "$w/Widget/Api.lean" ] && grep -q 'name = "Widget"' "$w/lakefile.toml" \
  && models check Widget; then ok "model new writes a model that passes check"
else bad "model new"; cat "$log"; fi
if (cd "$w" && lake exe leanto model new Widget) > "$log" 2>&1; then bad "model new twice passed"
elif grep -q "already exists" "$log"; then ok "model new refuses an existing folder"
else bad "model new twice: refusal does not name the folder"; cat "$log"; fi
fi

if [ "$part" = no-toml ]; then
step "convention: no leanto.toml says how to adopt, changes nothing"
mkdir -p "$d/empty"
if (cd "$w" && lake exe leanto --root "$d/empty" models) > "$log" 2>&1 \
  && grep -q "does not use the model convention" "$log"; then ok "guidance without leanto.toml"
else bad "guidance without leanto.toml"; cat "$log"; fi
fi

[ $fails -eq 0 ] && echo "models convention: $part passed" || { echo "models convention: FAILED"; exit 1; }
