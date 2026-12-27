#!/usr/bin/env bash
# What the skill tells an agent about Lean (skills/leanto/lean.md) is so: its Lean is checked and can be translated, each lemma that it
# names exists, and its specs count for the functions.   (in the dev image, leanto built: bin/dev bash tests/skill/run.sh <scratch>)
set -euo pipefail
cd "$(dirname "$0")/../.."
d="$1/skill"; rm -rf "$d"; mkdir -p "$d"; md=skills/leanto/lean.md
fail() { echo "FAIL: $*"; exit 1; }
cp lean-toolchain "$d/"
printf 'name = "skill"\n[[require]]\nname = "leanto"\npath = "%s"\n[[lean_lib]]\nname = "Till"\n' "$PWD" > "$d/lakefile.toml"
# (`{}` in the text is the empty map: `open … in` isn't needed for the lemmas, which are written `Map.…` and `Set.…`)
{ echo 'import Leanto'; sed -n '/^```lean$/,/^```$/p' "$md" | grep -v '^```'; echo 'open Leanto'
  grep -o '`\(Map\|Set\)\.[A-Za-z?_]*' "$md" | tr -d '`' | sort -u | sed 's/^/#check @/'; } > "$d/Till.lean"
[ "$(grep -c '^#check' "$d/Till.lean")" -ge 20 ] || fail "found too few lemmas in $md"
cd "$d"
lake build Till > build.log 2>&1 || { grep -A5 'error' build.log; fail "$md: its Lean"; }
if grep -q "declaration uses 'sorry'" build.log; then fail "$md: a sorry"; fi
lake exe leanto lint Till > lint.log 2>&1 || { cat lint.log; fail "$md: its Lean doesn't translate"; }
LEANTO_KERNEL=skip lake exe leanto gen Till --to ts --out gen --proofs Till --require-spec=all > gen.log 2>&1 || { cat gen.log; fail "$md: a spec of its doesn't count"; }
echo "skill: $(grep -c '^#check' Till.lean) lemmas exist; its Lean is proved, translates, and its specs count"
