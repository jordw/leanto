#!/bin/sh
# The agent workflow in a fresh host (run inside the dev image, from the
# repo root: bin/dev sh tests/init/workflow.sh [<dir>]; the init lane runs
# it): proposals vs approved specs, the installed skill, and approved
# contracts in generated comments, on a TypeScript host (through the
# binary, no init.sh) and a Ruby host, plus the Rust scaffold.
#   - skill: installed at .agents/skills/leanto/ and .claude/skills/leanto/
#     (identical, front matter present, no checkout paths); a locally
#     edited copy is kept on rerun (--force restores it), a deleted one
#     recreated, a second init changes nothing
#   - empty proposals: check passes with only proposals/README.md there
#   - a proved draft (proposals/Discount.lean, proved in Proofs/) passes
#     check but does NOT appear in generated comments; after adoption
#     (move the def into Specs/, delete the proposal, repoint the proof)
#     it does, with no duplicate declaration
#   - comments: specified functions list their proved specs, an
#     unspecified one says `specs: none`
#   - a rule change that breaks a proof: check and gen fail, gen-dev
#     regenerates, and the approved spec file is byte-identical throughout
#   - the skill's commands run from the host root with the binary alone
#     (no checkout on the path beyond the lakefile's leanto require)
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-workflow-test}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/workflow: $*" >&2; exit 1; }
tree() { (cd "$1" && find . -path '*/.lake' -prune -o -type f -print | LC_ALL=C sort | xargs cksum); }
rendered() {
  if grep -rn --exclude-dir=.lake '{{[a-z_]*}}' "$1"; then fail "unreplaced template keys in $1 (above)"; fi
}
[ -x "$leanto" ] || fail "leanto was not built"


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

# the draft and its proof, used in both hosts below
draft() {
  cat > "$1/proposals/Discount.lean" <<'EOF'
import Logic

namespace Logic.Spec

/-- No discount, no change. -/
def discountAtZero : Prop :=
  ∀ cents, discounted cents 0 = cents

end Logic.Spec
EOF
  cat > "$1/Proofs/Discount.lean" <<'EOF'
import proposals.Discount

namespace Logic

theorem discountAtZero : Spec.discountAtZero := by
  intro cents
  simp [discounted]

end Logic
EOF
}
adopt() { # adopt <logicdir>: move the draft into Specs/, repoint the proof
  sed -i 's|^end Logic.Spec$|/-- No discount, no change. -/\ndef discountAtZero : Prop :=\n  ∀ cents, discounted cents 0 = cents\n\nend Logic.Spec|' "$1/Specs/Logic.lean"
  rm "$1/proposals/Discount.lean"
  sed -i 's|^import proposals.Discount$|import Specs.Logic|' "$1/Proofs/Discount.lean"
}
skillchecks() { # skillchecks <host>: both copies present, identical, sane
  cmp "$1/.agents/skills/leanto/SKILL.md" "$1/.claude/skills/leanto/SKILL.md" \
    || fail "the two installed skills differ ($1)"
  cmp "$1/.agents/skills/leanto/SKILL.md" "$root/templates/skill-specs.md" \
    || fail "the installed skill is not the shipped templates/skill-specs.md ($1)"
  grep -q '^name: leanto$' "$1/.agents/skills/leanto/SKILL.md" \
    || fail "skill front matter: no name ($1)"
  grep -q '^description:.*[Uu]se when' "$1/.agents/skills/leanto/SKILL.md" \
    || fail "skill front matter: description has no activation criteria ($1)"
  if grep -qE '/Users/|/work/|/var/folders/' "$1/.agents/skills/leanto/SKILL.md"; then
    fail "skill names a checkout path ($1)"
  fi
  # every relative link in the skill resolves inside the skill directory
  for link in $(grep -oE '\]\(([^)]+)\)' "$1/.agents/skills/leanto/SKILL.md" | sed 's/.*(\(.*\))/\1/'); do
    case "$link" in http://*|https://*|'#'*) continue;; esac
    [ -e "$1/.agents/skills/leanto/$link" ] || fail "skill link $link does not resolve ($1)"
  done
}

echo "== workflow: TypeScript host through the binary"
h="$t/ts"; mkdir -p "$h/src"
printf '{"name": "shop", "private": true, "type": "module"}\n' > "$h/package.json"
printf '{"compilerOptions": {"target": "es2022", "module": "nodenext", "moduleResolution": "nodenext", "strict": true}, "include": ["src"]}\n' > "$h/tsconfig.json"
printf 'import { subtotal } from "./logic/Logic.js";\nexport const t = subtotal([]);\n' > "$h/src/main.ts"
seed_old "$h"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/ts.out" 2>&1 \
  || { cat "$t/ts.out"; fail "init (ts workflow host)"; }
skillchecks "$h"
[ -f "$h/logic/proposals/README.md" ] || fail "no proposals/README.md in the scaffold"
[ "$(ls "$h/logic/proposals")" = "README.md" ] || fail "proposals/ is not the empty set (README only)"
rendered "$h"
grep -q 'name = "Proposals"' "$h/logic/lakefile.toml" || fail "lakefile.toml: no Proposals library"
grep -q 'globs = \["proposals.+"\]' "$h/logic/lakefile.toml" || fail "lakefile.toml: Proposals glob"
grep -q '"Proposals"' "$h/logic/lakefile.toml" || fail "lakefile.toml: Proposals not a default target"
# approved contracts in the generated comments; an unspecified function says so
grep -q 'proved: Logic.Spec.discountNeverRaises (Specs/Logic.lean' "$h/src/logic/Logic.ts" \
  || { grep -n 'specs:\|proved:' "$h/src/logic/Logic.ts"; fail "ts: discountNeverRaises not listed as proved"; }
grep -q 'proved: Logic.Spec.subtotalOfAppend (Specs/Logic.lean' "$h/src/logic/Logic.ts" \
  || fail "ts: subtotalOfAppend not listed as proved"
grep -q 'specs: none' "$h/src/logic/Logic.ts" || fail "ts: no unspecified function says 'specs: none'"
# (bin/test without --verify leaves out the kernel's check, and the file has to say so)
says='translation: proved'; [ "${LEANTO_KERNEL:-}" != skip ] || says="translation: NOT checked by Lean's kernel"
grep -q "$says" "$h/src/logic/Logic.ts" || fail "ts: no line '$says'"
# the empty proposal set checks, and a second init changes nothing
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "ts: check with an empty proposal set"
# the signatures, imported from where init puts the code
(cd "$h" && npm run -s logic:api) > "$t/ts-api.out" 2>&1 && grep -q 'from "./src/logic/Logic' "$t/ts-api.out" \
  || { cat "$t/ts-api.out"; fail "ts: logic:api"; }
(cd "$h" && npm run -s logic:lint) > "$t/ts-lint.out" 2>&1 || { cat "$t/ts-lint.out"; fail "ts: logic:lint"; }
# the summary command the agents snippet lists, from logic/ as specified there
(cd "$h/logic" && lake exe leanto summary Specs proposals Proofs) > "$t/ts-summary.out" 2>&1 \
  || { cat "$t/ts-summary.out"; fail "ts: leanto summary from logic/"; }
grep -q 'discountNeverRaises' "$t/ts-summary.out" || { cat "$t/ts-summary.out"; fail "ts: summary does not name the approved spec"; }
before=$(tree "$h")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root" --no-build) > "$t/ts2.out" 2>&1 \
  || { cat "$t/ts2.out"; fail "second init (ts workflow)"; }
[ "$before" = "$(tree "$h")" ] || { diff "$before" "$(tree "$h")"; fail "the second init changed files (ts)"; }

echo "== workflow: a locally edited skill is kept; a deleted one recreated; --force restores"
echo "locally edited by the host team" >> "$h/.agents/skills/leanto/SKILL.md"
edited=$(cksum < "$h/.agents/skills/leanto/SKILL.md")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root" --no-build) > "$t/ts3.out" 2>&1 \
  || { cat "$t/ts3.out"; fail "init after editing the skill"; }
grep -q 'kept.*\.agents/skills/leanto/SKILL\.md' "$t/ts3.out" || { cat "$t/ts3.out"; fail "the edited skill is not reported kept"; }
[ "$edited" = "$(cksum < "$h/.agents/skills/leanto/SKILL.md")" ] || fail "rerun overwrote the locally edited skill"
grep -q 'locally edited by the host team' "$h/.agents/skills/leanto/SKILL.md" || fail "rerun lost the local edit"
rm "$h/.claude/skills/leanto/SKILL.md"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root" --no-build) > "$t/ts4.out" 2>&1 \
  || { cat "$t/ts4.out"; fail "init after deleting the claude skill copy"; }
cmp "$h/.claude/skills/leanto/SKILL.md" "$root/templates/skill-specs.md" || fail "the deleted skill copy was not recreated from the shipped version"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root" --no-build --force) > "$t/ts5.out" 2>&1 \
  || { cat "$t/ts5.out"; fail "init --force (skill)"; }
cmp "$h/.agents/skills/leanto/SKILL.md" "$root/templates/skill-specs.md" || fail "--force did not restore the edited skill"

echo "== workflow: a proved draft checks, but is not an approved contract"
draft "$h/logic"
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "ts: check does not prove the draft in proposals/"
(cd "$h" && npm run logic:gen) > /dev/null 2>&1 || fail "ts: gen with a proved draft"
if grep -q discountAtZero "$h/src/logic/Logic.ts"; then fail "ts: the draft discountAtZero appears in generated comments before adoption"; fi
grep -q 'proved: Logic.Spec.discountNeverRaises' "$h/src/logic/Logic.ts" || fail "ts: approved spec lost from comments with a draft present"

echo "== workflow: adoption moves the draft into Specs/ (no duplicate, comments update)"
before_specs=$(cksum < "$h/logic/Specs/Logic.lean")
adopt "$h/logic"
(cd "$h" && npm run logic:check) > /dev/null 2>&1 || fail "ts: check after adoption"
(cd "$h" && npm run logic:gen) > /dev/null 2>&1 || fail "ts: gen after adoption"
grep -q 'proved: Logic.Spec.discountAtZero (Specs/Logic.lean' "$h/src/logic/Logic.ts" \
  || { grep -n discountAtZero "$h/src/logic/Logic.ts"; fail "ts: adopted spec not listed (Specs/Logic.lean) in comments"; }
grep -q 'proposals/Discount' "$h/src/logic/Logic.ts" && fail "ts: a comment still points at the deleted proposal module"
[ ! -e "$h/logic/proposals/Discount.lean" ] || fail "adoption left the proposal file behind"

echo "== workflow: a rule change that breaks the proof (spec untouched throughout)"
specsum=$(cksum < "$h/logic/Specs/Logic.lean")
cp "$h/logic/Logic.lean" "$t/Logic.lean.bak"
sed -i 's|cents - cents \* min percent 100 / 100|cents + cents * min percent 100 / 100|' "$h/logic/Logic.lean"
grep -q 'cents + cents' "$h/logic/Logic.lean" || fail "the rule change did not apply"
if (cd "$h" && npm run logic:check) > "$t/ts-break.out" 2>&1; then fail "ts: check passed after the rule change broke the proof"; fi
if (cd "$h" && npm run logic:gen) > /dev/null 2>&1; then fail "ts: gen passed after the rule change broke the proof"; fi
(cd "$h" && npm run logic:gen-dev) > /dev/null 2>&1 || fail "ts: gen-dev blocked while the proof is broken"
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "the approved spec changed during repair"
cp "$t/Logic.lean.bak" "$h/logic/Logic.lean"
(cd "$h" && npm run logic:gen && npm run logic:check) > /dev/null 2>&1 || fail "ts: gen/check after restoring the rule"
[ "$specsum" = "$(cksum < "$h/logic/Specs/Logic.lean")" ] || fail "the approved spec changed by the restore"
# Lean is the oracle for a generated-code test (the skill's eval command, from the host root)
evalout=$(cd "$h" && npm run -s logic:eval -- 'discounted 849 15' 2>/dev/null)
case "$evalout" in *722*) ;; *) fail "ts: logic:eval gave '$evalout', expected 722";; esac

echo "== workflow: Ruby host (non-TypeScript) through the binary"
h="$t/rb"; mkdir -p "$h"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
seed_old "$h"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/rb.out" 2>&1 \
  || { cat "$t/rb.out"; fail "init (rb workflow host)"; }
skillchecks "$h"
cmp "$h/.agents/skills/leanto/SKILL.md" "$t/ts/.agents/skills/leanto/SKILL.md" \
  || fail "the skill installed for rb differs from the one for ts"
rendered "$h"
grep -q 'proved: Logic.Spec.discountNeverRaises (Specs/Logic.lean' "$h/lib/logic/logic.rb" \
  || { grep -n 'specs:\|proved:' "$h/lib/logic/logic.rb" | head; fail "rb: discountNeverRaises not listed as proved"; }
grep -q 'specs: none' "$h/lib/logic/logic.rb" || fail "rb: no unspecified function says 'specs: none'"
(cd "$h" && ruby -w -e 'require_relative "lib/logic/logic"; raise "subtotal" unless Logic.subtotal([Logic::LineItem.new("a", 250, 3), Logic::LineItem.new("b", 99, 1)]) == 849') \
  || fail "ruby run (rb workflow host)"
before=$(tree "$h")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --leanto-path "$root" --no-build) > "$t/rb2.out" 2>&1 \
  || { cat "$t/rb2.out"; fail "second init (rb workflow)"; }
[ "$before" = "$(tree "$h")" ] || fail "the second init changed files (rb)"
draft "$h/logic"
(cd "$h" && bin/logic check) > /dev/null 2>&1 || fail "rb: check does not prove the draft"
(cd "$h" && bin/logic gen) > /dev/null 2>&1 || fail "rb: gen with a proved draft"
if grep -q discountAtZero "$h/lib/logic/logic.rb"; then fail "rb: the draft appears in generated comments before adoption"; fi
adopt "$h/logic"
(cd "$h" && bin/logic check && bin/logic gen) > /dev/null 2>&1 || fail "rb: check/gen after adoption"
grep -q 'proved: Logic.Spec.discountAtZero (Specs/Logic.lean' "$h/lib/logic/logic.rb" \
  || fail "rb: adopted spec not listed in comments"

echo "== workflow: Rust host scaffold (the sixth target)"
h="$t/rs"; mkdir -p "$h/src"
printf '[package]\nname = "shop"\nversion = "0.1.0"\nedition = "2021"\n' > "$h/Cargo.toml"
printf 'fn main() { println!("shop"); }\n' > "$h/src/main.rs"
seed_old "$h"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/rs.out" 2>&1 \
  || { cat "$t/rs.out"; fail "init (rs workflow host)"; }
skillchecks "$h"
rendered "$h"
grep -qF -- '--to rs --out gen/logic --proofs Specs Proofs' "$h/bin/logic" || { cat "$h/bin/logic"; fail "rs: bin/logic does not generate with proofs"; }
grep -qF 'run gen-dev build Logic && run gen-dev exe leanto --root "$dir" gen Logic --to rs' "$h/bin/logic" || { cat "$h/bin/logic"; fail "rs: no gen-dev"; }
[ -f "$h/gen/logic/Cargo.toml" ] && [ -f "$h/gen/logic/src/lib.rs" ] && [ -f "$h/gen/logic/src/rt.rs" ] \
  || { find "$h/gen" -type f; fail "rs: generated crate missing"; }
grep -q 'discountNeverRaises' "$h/gen/logic/src/logic.rs" || fail "rs: approved spec not in generated comments"
grep -q 'specs: none' "$h/gen/logic/src/logic.rs" || fail "rs: no unspecified function says 'specs: none'"
[ -f "$h/logic/proposals/README.md" ] || fail "rs: no proposals/README.md"

echo "workflow: skill install/preserve, proposals draft->adopt, contracts in comments, broken-proof gen/gen-dev, ts+rb full workflow, rs scaffold ok"
