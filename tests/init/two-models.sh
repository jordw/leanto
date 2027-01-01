#!/bin/sh
# What `leanto init` wrote, once there is a second model (`leanto model new`): the host commands take both, and each model has the same
# files. Run in the dev container, after `lake build leanto`:
#   sh tests/init/two-models.sh [<scratch dir>]
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-two-models-test}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/two-models: $1" >&2; [ -z "${2:-}" ] || cat "$2" >&2; exit 1; }
[ -x "$leanto" ] || fail "leanto was not built"
h="$t/rb"; mkdir -p "$h"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/init.out" 2>&1 || fail "init" "$t/init.out"
(cd "$h/logic" && lake exe leanto model new Rates) > "$t/new.out" 2>&1 || fail "model new" "$t/new.out"
[ "$(cd "$h/logic/Logic" && ls)" = "$(cd "$h/logic/Rates" && ls)" ] || { ls "$h/logic/Logic" "$h/logic/Rates" >&2; fail "the two models have other files"; }
grep -qxF 'defaultTargets = ["Logic", "Rates"]' "$h/logic/lakefile.toml" || fail "the new model is not a default target" "$h/logic/lakefile.toml"
# machines: both models' run
(cd "$h" && bin/logic machines) > "$t/machines.out" 2>&1 || fail "bin/logic machines" "$t/machines.out"
grep -q '^Logic.counter: OK' "$t/machines.out" && grep -q '^Rates.counter: OK' "$t/machines.out" || fail "a machine was not run" "$t/machines.out"
# eval: of the first model, and of the one that is named
[ "$(cd "$h" && bin/logic eval 'discounted 849 15' 2> "$t/eval.err")" = '"722"' ] || fail "eval" "$t/eval.err"
[ "$(cd "$h" && LEANTO_MODEL=Rates bin/logic eval 'doubled 21' 2> "$t/eval.err")" = '"42"' ] || fail "eval of the second model" "$t/eval.err"
if (cd "$h" && bin/logic eval 'doubled 21') > /dev/null 2>&1; then fail "eval found the second model's function in the first"; fi
# gen-dev: every model
echo 'theorem Rates.wrong : (1 : Nat) = 2 := rfl' >> "$h/logic/Rates/Proof.lean"
rm "$h/lib/logic/rates/api.rb" "$h/lib/logic/logic/api.rb"
(cd "$h" && bin/logic gen-dev) > "$t/gen-dev.out" 2>&1 || fail "gen-dev" "$t/gen-dev.out"
[ -f "$h/lib/logic/rates/api.rb" ] && [ -f "$h/lib/logic/logic/api.rb" ] || fail "gen-dev left out a model" "$t/gen-dev.out"
# a model that is written again: the code of one that uses it goes by what it was, so that is too
api="$h/logic/Logic/Api.lean"; kind() { printf '\nnamespace Logic\n@[leanto] inductive Kind | %s deriving DecidableEq\n@[leanto] def isPlain (k : Kind) : Bool := k == .plain\nend Logic\n' "$1"; }
cp "$api" "$t/Api.lean"; kind 'plain | rare' >> "$api"
{ echo 'import Logic.Api'; cat "$h/logic/Rates/Api.lean"; printf '\nnamespace Rates\n@[leanto] def isRare (k : Logic.Kind) : Bool := k == .rare\nend Rates\n'; } > "$t/Rates.lean"
cp "$t/Rates.lean" "$h/logic/Rates/Api.lean"
(cd "$h" && bin/logic gen-dev) > "$t/kinds.out" 2>&1 || fail "gen-dev of a model that uses another" "$t/kinds.out"
before=$(cksum < "$h/lib/logic/rates/api.rb")
(cd "$h" && bin/logic gen-dev Logic) > "$t/same.out" 2>&1 || fail "gen-dev Logic" "$t/same.out"
! grep -q 'uses what changed' "$t/same.out" || fail "nothing changed, and Rates is written again" "$t/same.out"
{ cat "$t/Api.lean"; kind 'plain | rare | lost'; } > "$api"
(cd "$h" && bin/logic gen-dev Logic) > "$t/third.out" 2>&1 || fail "gen-dev Logic, changed" "$t/third.out"
grep -q 'Rates uses what changed' "$t/third.out" && [ "$before" != "$(cksum < "$h/lib/logic/rates/api.rb")" ] || fail "the code of Rates is stale" "$t/third.out"
# a model that is gone: so is its code
mv "$h/logic/Rates" "$t/"
(cd "$h" && bin/logic gen-dev) > "$t/gone.out" 2>&1 || fail "gen-dev without Rates" "$t/gone.out"
[ ! -e "$h/lib/logic/rates/api.rb" ] && ! grep -q Rates "$h/lib/logic/.leanto-files" && [ -f "$h/lib/logic/logic/api.rb" ] || fail "the code of a model that is gone stays" "$t/gone.out"
# code of a module that was never a model here stays, and so does a model's in a language that leanto.toml doesn't give it
mkdir -p "$h/lib/logic/other"; echo "# theirs" > "$h/lib/logic/other/api.rb"; cp "$h/lib/logic/.leanto-files" "$t/listed"
sed -n 's#^logic/api.rb#other/api.rb#;s#Logic.Api#Other.Api#;/^other/p' "$t/listed" >> "$h/lib/logic/.leanto-files"
(cd "$h" && bin/logic gen-dev) > "$t/theirs.out" 2>&1 || fail "gen-dev beside another project's code" "$t/theirs.out"
[ -f "$h/lib/logic/other/api.rb" ] && grep -q "holds the code of Other, which is no model here" "$t/theirs.out" || fail "another project's code is gone, or not told" "$t/theirs.out"
rm -r "$h/lib/logic/other"; cp "$t/listed" "$h/lib/logic/.leanto-files"
# (what Lake built of it is still there)
if (cd "$h/logic" && lake exe leanto eval Rates.Api 'doubled 21') > "$t/noeval.out" 2>&1; then fail "eval of a model that is gone, by its module" "$t/noeval.out"; fi
grep -q 'there is no model Rates here' "$t/noeval.out" || fail "eval doesn't say that the model is gone" "$t/noeval.out"
# a model whose source is in a library's own folder (srcDir) is there
mkdir -p "$h/logic/lib/Rates"; cp "$t/Rates/Api.lean" "$h/logic/lib/Rates/"; mkdir -p "$h/lib/logic/rates"; echo "# its" > "$h/lib/logic/rates/api.rb"
sed -n 's#^logic/api.rb#rates/api.rb#;s#Logic.Api#Rates.Api#;/^rates/p' "$t/listed" >> "$h/lib/logic/.leanto-files"
(cd "$h" && bin/logic gen-dev) > "$t/src.out" 2>&1 || fail "gen-dev beside a library with a srcDir" "$t/src.out"
[ -f "$h/lib/logic/rates/api.rb" ] || fail "the code of a model in a srcDir is gone" "$t/src.out"
rm -r "$h/lib/logic/rates" "$h/logic/lib"; cp "$t/listed" "$h/lib/logic/.leanto-files"
if (cd "$h" && bin/logic eval --model Rates 'doubled 21') > "$t/noeval.out" 2>&1; then fail "eval of a model that is gone" "$t/noeval.out"; fi
# init again adds nothing: neither a machine that was taken out, nor its own list of default targets
rm "$h/logic/Logic/Machine.lean"; before=$(cksum < "$h/logic/lakefile.toml")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build --leanto-path "$root") > "$t/again.out" 2>&1 || fail "init again" "$t/again.out"
[ ! -e "$h/logic/Logic/Machine.lean" ] || fail "init again wrote a machine that was deleted"
[ "$before" = "$(cksum < "$h/logic/lakefile.toml")" ] || fail "init again changed the lakefile" "$h/logic/lakefile.toml"
echo "two-models: the same files, defaultTargets, machines, eval by LEANTO_MODEL, gen-dev of every model, and of what uses it, and a model that is gone ok"
