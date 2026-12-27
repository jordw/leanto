#!/bin/sh
# The commands that `leanto init` gives a host, as an agent uses them: lint, api, models, model new, one model of several, eval of another
# model and of a batch, check --json; quiet where nobody watches.   Run in the dev container, after `lake build leanto`:
#   sh tests/init/host-commands.sh <scratch dir> rb|ts     (bin/logic, or the npm scripts)
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="$1-$2"; lang="$2"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/host-commands ($lang): $1" >&2; [ -z "${2:-}" ] || cat "$2" >&2; exit 1; }
[ -x "$leanto" ] || fail "leanto was not built"
h="$t/host"; mkdir -p "$h"
if [ "$lang" = ts ]; then
  echo '{ "name": "h", "private": true, "type": "module" }' > "$h/package.json"
  l() { c=$1; shift; (cd "$h" && npm run -s "logic:$c" -- "$@") > "$t/out" 2> "$t/err"; }
else
  printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
  l() { (cd "$h" && bin/logic "$@") > "$t/out" 2> "$t/err"; }
fi
both() { cat "$t/out" "$t/err" > "$t/both"; }
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build --leanto-path "$root") > "$t/init.out" 2>&1 || fail "init" "$t/init.out"
for f in .agents .claude; do
  cmp "$h/$f/skills/leanto/SKILL.md" skills/leanto/SKILL.md && cmp "$h/$f/skills/leanto/lean.md" skills/leanto/lean.md || fail "the skill"
done
# every command that the skill and AGENTS.md name is one
grep -q "Expected values in host tests" "$h/AGENTS.md" || fail "AGENTS.md" "$h/AGENTS.md"

l gen || { both; fail "gen" "$t/both"; }
l model new Rates || { both; fail "model new" "$t/both"; }
l models && grep -q Rates "$t/out" || { both; fail "models" "$t/both"; }
l lint && grep -q '^Logic: ' "$t/out" && grep -q '^Rates: ' "$t/out" || { both; fail "lint" "$t/both"; }
l lint Rates && ! grep -q '^Logic: ' "$t/out" || { both; fail "lint of one model" "$t/both"; }
l api Rates && grep -q doubled "$t/out" && ! grep -q discounted "$t/out" || { both; fail "api of one model" "$t/both"; }
both; if grep -q 'trace: \|LEAN_PATH=\|Running job\|⠋' "$t/both"; then fail "Lake's own lines where no terminal is" "$t/both"; fi

[ "$(l eval 'discounted 849 15' && cat "$t/out")" = '"722"' ] || fail "eval" "$t/err"
[ "$(l eval --model Rates 'doubled 21' && cat "$t/out")" = '"42"' ] || fail "eval of another model" "$t/err"
if l eval --model Nope 'doubled 21'; then fail "eval of a model that isn't there"; fi
grep -q 'no model Nope' "$t/err" || fail "eval of a model that isn't there says" "$t/err"
printf '{"expr": "discounted", "args": ["849", "15"]}\n"discounted 10 200"\n' > "$h/cases.jsonl"
l eval --batch cases.jsonl && [ "$(cat "$t/out")" = "$(printf '"722"\n"0"')" ] || { both; fail "eval --batch" "$t/both"; }

l check --json && [ "$(wc -l < "$t/out")" = 1 ] && grep -q '"ok":true' "$t/out" || { both; fail "check --json" "$t/both"; }
echo 'theorem Rates.wrong : (1 : Nat) = 2 := rfl' >> "$h/logic/Rates/Proof.lean"
l gen Logic || { both; fail "gen of the model that is right" "$t/both"; }
if l check --json; then fail "check of a broken proof"; fi
grep -q '"ok":false' "$t/out" && grep -q 'Rates/Proof.lean' "$t/out" || { both; fail "check --json of a broken proof" "$t/both"; }
l lint || { both; fail "lint, which reads no proof" "$t/both"; }
echo "host-commands ($lang): ok"
