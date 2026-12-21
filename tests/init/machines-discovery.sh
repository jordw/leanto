#!/bin/sh
# Machine discovery after `leanto init`, and what each host command
# says it did not check (run inside the dev image, from the repo root:
# bin/dev sh tests/init/machines-discovery.sh [<dir>]; the init lane
# runs it). A freshly initialized project now declares its model
# library with a glob (and a Machines glob library), so adding
# <Model>/Machine.lean or Machines/<Name>/Machine.lean needs no
# lakefile edit: `leanto machines check` builds and runs them.
# A project initialized by an earlier version (roots list, no Machines
# library) gets the exact line to add. And `bin/logic check`/`gen`,
# `leanto models check`, `leanto machines check` and the generated CI
# workflow each say what they did and did not verify.
set -eu
root=$(pwd)
leanto="$root/.lake/build/bin/leanto"
t="${1:-${TMPDIR:-/tmp}/leanto-init-machines-test}"
rm -rf "$t" && mkdir -p "$t"
fail() { echo "tests/init/machines-discovery: $*" >&2; exit 1; }
[ -x "$leanto" ] || fail "leanto was not built"

echo "== machines-discovery: a fresh host, a Machine.lean beside the model, and one under Machines/"
h="$t/rb"; mkdir -p "$h"
printf 'source "https://rubygems.org"\n' > "$h/Gemfile"
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --build --leanto-path "$root") > "$t/init.out" 2>&1 \
  || { cat "$t/init.out"; fail "init (fresh host)"; }
grep -qx 'globs = \["Logic.+"\]' "$h/logic/lakefile.toml" \
  || { cat "$h/logic/lakefile.toml"; fail "fresh lakefile: the model library is not a glob"; }
grep -qx 'globs = \["Machines.+"\]' "$h/logic/lakefile.toml" \
  || { cat "$h/logic/lakefile.toml"; fail "fresh lakefile: no Machines glob library"; }
if grep -q '^roots = ' "$h/logic/lakefile.toml"; then
  cat "$h/logic/lakefile.toml"; fail "fresh lakefile still lists roots"
fi
# A second init changes nothing in the lakefile (in particular the
# Machines library is not added to defaultTargets).
before=$(cksum < "$h/logic/lakefile.toml")
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" init --no-build --leanto-path "$root") > "$t/init2.out" 2>&1 \
  || { cat "$t/init2.out"; fail "second init (fresh host)"; }
[ "$before" = "$(cksum < "$h/logic/lakefile.toml")" ] \
  || { cat "$t/init2.out"; cat "$h/logic/lakefile.toml"; fail "the second init changed the lakefile"; }
grep -q 'Run the machines, if any' "$h/.github/workflows/logic.yml" \
  && grep -q 'machines check' "$h/.github/workflows/logic.yml" \
  || { cat "$h/.github/workflows/logic.yml"; fail "the CI workflow does not run the machines"; }

mkdir -p "$h/logic/Logic" "$h/logic/Machines/Solo"
cat > "$h/logic/Logic/Machine.lean" <<'EOF'
import Leanto

namespace Logic

open Leanto

inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

@[leanto_machine] def counter : Machine Nat In where
  init := 0
  step s i := match i with
    | .add1 => if s < 4 then some (s + 1) else none
    | .add2 => if s + 2 ≤ 4 then some (s + 2) else none
  inputs := [.add1, .add2]
  invariants := [⟨"atMostFour", fun s => s ≤ 4⟩]
  settled s := s == 4

end Logic
EOF
cat > "$h/logic/Machines/Solo/Machine.lean" <<'EOF'
import Leanto

namespace Machines.Solo

open Leanto

inductive In where
  | add1
  | add2
  deriving Repr, DecidableEq, EncodeJson, DecodeJson

@[leanto_machine] def sweep : Machine Nat In where
  init := 0
  step s i := match i with
    | .add1 => if s < 3 then some (s + 1) else none
    | .add2 => if s + 2 ≤ 3 then some (s + 2) else none
  inputs := [.add1, .add2]
  invariants := [⟨"atMostThree", fun s => s ≤ 3⟩]
  settled s := s == 3

end Machines.Solo
EOF

# No manual lakefile edit, no prior `lake build` by hand: machines
# check builds the discovered modules itself.
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" --root logic machines check) > "$t/machines.out" 2>&1 \
  || { cat "$t/machines.out"; fail "machines check on a freshly initialized host"; }
grep -q '^Logic.counter: OK' "$t/machines.out" || { cat "$t/machines.out"; fail "Logic.Machine was not run"; }
grep -q '^Machines.Solo.sweep: OK' "$t/machines.out" || { cat "$t/machines.out"; fail "Machines/Solo/Machine.lean was not run"; }
tail -n 1 "$t/machines.out" | grep -q 'ran the routine tier only' \
  || { tail -n 3 "$t/machines.out"; fail "machines check: final line does not scope the tier"; }

# bin/logic check verifies models/proofs/generated code and says, last,
# that the machines were not run by it (naming them).
(cd "$h" && bin/logic check) > "$t/check.out" 2>&1 \
  || { cat "$t/check.out"; fail "bin/logic check with machines present"; }
grep -q 'leanto models check: 1 model(s) ok' "$t/check.out" || { cat "$t/check.out"; fail "bin/logic check: models summary missing"; }
tail -n 1 "$t/check.out" | grep -q 'machines present but NOT run here (Logic.Machine, Machines.Solo.Machine' \
  || { tail -n 3 "$t/check.out"; fail "bin/logic check: final line does not say the machines were not run"; }

# bin/logic gen and gen-dev: their final lines scope proofs and machines.
(cd "$h" && bin/logic gen) > "$t/gen.out" 2>&1 \
  || { cat "$t/gen.out"; fail "bin/logic gen with machines present"; }
tail -n 1 "$t/gen.out" | grep -q 'machines present but NOT run here' \
  || { tail -n 3 "$t/gen.out"; fail "bin/logic gen: final line does not say the machines were not run"; }
(cd "$h" && bin/logic gen-dev) > "$t/gen-dev.out" 2>&1 \
  || { cat "$t/gen-dev.out"; fail "bin/logic gen-dev"; }
tail -n 1 "$t/gen-dev.out" | grep -q 'no --proofs was given, so no specs/proofs were checked' \
  || { tail -n 3 "$t/gen-dev.out"; fail "bin/logic gen-dev: final line does not say no proofs were checked"; }
(cd "$h" && bin/logic gen) > /dev/null 2>&1 || fail "bin/logic gen after gen-dev"

echo "== machines-discovery: an earlier version's lakefile (roots list, no Machines library)"
# The 0.8.1-shaped lakefile: the model library rooted at its three
# modules, no Machines library. machines check must fail naming the
# exact lines to add, for both machine placements.
python - "$h/logic/lakefile.toml" <<'EOF'
import pathlib, sys
p = pathlib.Path(sys.argv[1]); t = p.read_text()
t = t.replace('globs = ["Logic.+"]', 'roots = ["Logic.Api", "Logic.Proof", "Logic.Spec"]')
t = t.replace('[[lean_lib]]\nname = "Machines"\nglobs = ["Machines.+"]\n', '')
assert 'roots = ["Logic.Api", "Logic.Proof", "Logic.Spec"]' in t, t
assert 'name = "Machines"' not in t, t
p.write_text(t)
EOF
if (cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" --root logic machines check) > "$t/old.out" 2>&1; then
  fail "machines check passed under an uncovered (0.8.1-shaped) lakefile"
fi
grep -qF 'add "Logic.Machine" to the roots of [[lean_lib]] name = "Logic"' "$t/old.out" \
  || { cat "$t/old.out"; fail "old lakefile: no exact fix for Logic.Machine"; }
grep -qFx 'globs = ["Logic.+"]' "$t/old.out" \
  || { cat "$t/old.out"; fail "old lakefile: the globs replacement line is not named exactly"; }
grep -qF 'add exactly:' "$t/old.out" && grep -qFx 'name = "Machines"' "$t/old.out" \
  && grep -qFx 'globs = ["Machines.+"]' "$t/old.out" \
  || { cat "$t/old.out"; fail "old lakefile: no exact Machines stanza for Machines.Solo.Machine"; }

# Rerunning init brings that lakefile up to the glob form, and then
# the same machines check passes with no further edit.
(cd "$h/logic" && lake exe leanto init --no-build) > "$t/reinit.out" 2>&1 \
  || { cat "$t/reinit.out"; fail "rerun init on the old-shaped lakefile"; }
grep -qx 'globs = \["Logic.+"\]' "$h/logic/lakefile.toml" \
  || { cat "$h/logic/lakefile.toml" "$t/reinit.out"; fail "rerun init did not bring the roots line up to the glob"; }
grep -qx 'globs = \["Machines.+"\]' "$h/logic/lakefile.toml" \
  || { cat "$h/logic/lakefile.toml"; fail "rerun init did not add the Machines library"; }
(cd "$h" && env -u LEAN_PATH -u LEAN_SYSROOT "$leanto" --root logic machines check) > "$t/machines2.out" 2>&1 \
  || { cat "$t/machines2.out"; fail "machines check after rerun init"; }
grep -q '^Logic.counter: OK' "$t/machines2.out" || { cat "$t/machines2.out"; fail "Logic.Machine not run after rerun init"; }

echo "machines-discovery: fresh-host <Model>/Machine.lean and Machines/<Name>/Machine.lean run with no lakefile edit; old lakefile names the exact lines (and rerun init fixes it); check/gen/gen-dev/machines final lines and the CI machines step ok"
