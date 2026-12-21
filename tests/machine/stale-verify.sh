#!/usr/bin/env bash
# Machine checks, `check`, `gen` and `eval` read the current source, never a
# build left behind by an earlier edit:
#   bash tests/machine/stale-verify.sh
# A real host project made by `leanto init` holds a machine (and a helper
# module its step uses) and a @[leanto] function. Each edit is followed by the
# command alone, with no `lake build` in between; its output and exit code must
# equal the ones of the same command after an explicit `lake build`, which is
# Lean's own answer for that source (nothing is typed here as expected):
#   valid -> invalid, invalid -> valid, an edited dependency module, a source
#   that does not compile (Lean's error is shown, the exit is not 0), for the
#   standalone binary and for `lake exe leanto`; gen and eval after an edit.
set -uo pipefail
. tests/lanes/lib.sh
root="$PWD"
d="$(mktemp -d -t leanto-stale-verify.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }
bin="$root/.lake/build/bin/leanto"
[ -x "$bin" ] || { echo "FAIL: leanto was not built"; exit 1; }

mkdir -p "$d/app" && echo '{"name": "shop", "private": true}' > "$d/app/package.json"
(cd "$d/app" && "$bin" init --leanto-path "$root" --no-build --lang ts) > "$d/init.log" 2>&1 \
  || { cat "$d/init.log"; echo "FAIL: leanto init"; exit 1; }
proj="$d/app/logic"
[ -f "$proj/lakefile.toml" ] || { cat "$d/init.log"; echo "FAIL: no host project at $proj"; exit 1; }
mkdir -p "$proj/Stale"
cat > "$proj/Stale/Helper.lean" <<'LEAN'
namespace Stale
@[inline] def delta : Nat := 1
end Stale
LEAN
cat > "$proj/Stale/Machine.lean" <<'LEAN'
import Leanto
import Stale.Helper

namespace Stale
open Leanto

/-- Counts up by `delta` while below 3; the invariant holds only for small steps. -/
@[leanto_machine] def counter : Machine Nat Nat where
  init := 0
  step s _ := if s < 3 then some (s + delta) else none
  inputs := [0]
  invariants := [⟨"small", fun s => s < 5⟩]

end Stale
LEAN
cat > "$proj/Stale/Fn.lean" <<'LEAN'
import Leanto

namespace Stale
@[leanto] def bump (n : Nat) : Nat := n + 1
end Stale
LEAN
cat >> "$proj/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "Stale"
roots = ["Stale.Helper", "Stale.Machine", "Stale.Fn"]
TOML
(cd "$proj" && lake update && lake build Stale) > "$d/build.log" 2>&1 || { cat "$d/build.log"; echo "FAIL: build of the fresh project"; exit 1; }

norm() { sed -E 's/[0-9.]+s//g; s/[0-9.]+ ?ms//g' "$1"; }
runs() { # tag how: run the check as `how` (standalone | lake), output in $d/tag.{out,err,code}
  local tag="$1" how="$2"
  if [ "$how" = lake ]; then (cd "$proj" && lake exe leanto check Stale.Machine) > "$d/$tag.out" 2> "$d/$tag.err"
  elif [ "$how" = machines ]; then (cd "$proj" && "$bin" machines check Stale.Machine) > "$d/$tag.out" 2> "$d/$tag.err"
  else "$bin" --root "$proj" check Stale.Machine > "$d/$tag.out" 2> "$d/$tag.err"; fi
  echo $? > "$d/$tag.code"
}
# expect <label> <how> <want-exit-class>: run without building, then build and run
# again; the two must agree, and the exit must be the class wanted (0, or 1 = failing)
expect() {
  local label="$1" how="$2" want="$3"
  runs "stale" "$how"
  (cd "$proj" && lake build Stale) > "$d/rebuild.log" 2>&1
  runs "oracle" "$how"
  local c o; c="$(cat "$d/stale.code")"; o="$(cat "$d/oracle.code")"
  if [ "$o" != "$want" ]; then bad "$label: after lake build the exit is $o, expected $want"; cat "$d/oracle.out"
  elif [ "$c" != "$o" ] || ! cmp -s <(norm "$d/stale.out") <(norm "$d/oracle.out"); then
    bad "$label: without a rebuild the check differs from the one after lake build (exit $c vs $o)"; cat "$d/stale.out" "$d/stale.err"
  else ok "$label: $how check agrees with the rebuilt one (exit $o)"; fi
}
# reset: a freshly built valid state
for how in standalone lake machines; do
  sed -i 's/def delta : Nat := .*/def delta : Nat := 1/' "$proj/Stale/Helper.lean"
  sed -i 's/some (s + [a-z0-9 ]*)/some (s + delta)/' "$proj/Stale/Machine.lean"
  (cd "$proj" && lake build Stale) > "$d/b.log" 2>&1
  runs v0 "$how"
  [ "$(cat "$d/v0.code")" = 0 ] || { bad "$how: the valid machine does not pass"; cat "$d/v0.out" "$d/v0.err"; continue; }
  # 1. valid -> invalid (the machine's own module)
  sed -i 's/some (s + delta)/some (s + 9)/' "$proj/Stale/Machine.lean"
  expect "valid -> invalid" "$how" 1
  # 2. invalid -> valid
  sed -i 's/some (s + 9)/some (s + delta)/' "$proj/Stale/Machine.lean"
  expect "invalid -> valid" "$how" 0
  # 3. a dependency module: the machine's module is not edited
  sed -i 's/def delta : Nat := 1/def delta : Nat := 9/' "$proj/Stale/Helper.lean"
  expect "changed helper module" "$how" 1
  sed -i 's/def delta : Nat := 9/def delta : Nat := 1/' "$proj/Stale/Helper.lean"
  expect "helper restored" "$how" 0
  # 4. a source that does not compile: Lean's message, never success
  sed -i 's/some (s + delta)/some (s + nonexistentName)/' "$proj/Stale/Machine.lean"
  runs broken "$how"
  (cd "$proj" && lake build Stale) > "$d/broken.lake" 2>&1
  want_msg="$(grep -m1 -F 'error:' "$d/broken.lake" | sed -E 's/^.*error: //')"
  if [ "$(cat "$d/broken.code")" = 0 ]; then bad "$how: a source that does not compile passed"; cat "$d/broken.out"
  elif [ -z "$want_msg" ] || ! grep -F -q "$want_msg" "$d/broken.out" "$d/broken.err"; then
    bad "$how: Lean's error ($want_msg) is not shown"; cat "$d/broken.out" "$d/broken.err"
  else ok "$how: a compile error fails with Lean's message"; fi
  sed -i 's/some (s + nonexistentName)/some (s + delta)/' "$proj/Stale/Machine.lean"
done

# gen and eval: the function is edited, nothing rebuilt
gen_run() { "$bin" --root "$proj" gen Stale.Fn --to ts --out "$d/out-$1" > "$d/gen-$1.log" 2>&1; echo $? > "$d/gen-$1.code"; }
eval_run() { "$bin" --root "$proj" eval Stale.Fn 'Stale.bump 1' > "$d/eval-$1.out" 2> "$d/eval-$1.err"; echo $? > "$d/eval-$1.code"; }
(cd "$proj" && lake build Stale) > "$d/b.log" 2>&1
gen_run before; eval_run before
sed -i 's/n + 1/n + 7/' "$proj/Stale/Fn.lean"
gen_run stale; eval_run stale
(cd "$proj" && lake build Stale) > "$d/b.log" 2>&1
rm -rf "$d/out-oracle"; gen_run oracle; eval_run oracle
if [ "$(cat "$d/eval-oracle.out")" = "$(cat "$d/eval-before.out")" ]; then bad "eval: the edit changed nothing in Lean's answer"
elif cmp -s "$d/eval-stale.out" "$d/eval-oracle.out"; then ok "eval after an edit, no rebuild, prints the edited function's value"
else bad "eval after an edit printed a stale value: $(cat "$d/eval-stale.out") (Lean: $(cat "$d/eval-oracle.out"))"; fi
if [ "$(cat "$d/gen-stale.code")" = 0 ] && diff -r "$d/out-stale" "$d/out-oracle" > "$d/gen.diff" 2>&1; then ok "gen after an edit, no rebuild, writes what the rebuilt one writes"
else bad "gen after an edit differs from gen after lake build"; cat "$d/gen-stale.log" "$d/gen.diff"; fi
if diff -r "$d/out-before" "$d/out-oracle" > /dev/null 2>&1; then bad "gen: the edit changed no generated file"; fi

[ $fail = 0 ] || exit 1
echo "stale verify: machine checks, check, gen and eval read the current source"
