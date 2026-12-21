#!/usr/bin/env bash
# Review findings on `leanto check`'s soundness:  bash tests/machine/review.sh
# * a `canon` that is not an orbit representative (a constant) is not
#   accepted: the verdict is Lean's for the faithful twin without `canon`
#   (tests/machine/ReviewAnswers.lean), and it is the symmetry audit that says so;
# * a state type with a lossy `BEq` is refused by `@[leanto_machine]`, and a
#   liveness lasso naming an input outside `inputs` does not replay: both are
#   checked when the modules build (`#guard_msgs`, `#guard`).
set -uo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-review.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
dev_build tests.fixtures.machine.ReviewConstantCanon tests.fixtures.machine.ReviewLossyBeq tests.fixtures.machine.ReviewLassoInput \
  || bad "tests.fixtures.machine.ReviewLossyBeq / ReviewLassoInput did not build (the refusal or the replay check changed)"
(cd dev && lake env lean ../tests/machine/ReviewAnswers.lean) > "$d/lean.txt"
want="$(sed -n 's/^constCanon truth ok=\(.*\)$/\1/p' "$d/lean.txt")"
[ -n "$want" ] || bad "Lean printed no answer for constCanon"
leanto --root .. check tests.fixtures.machine.ReviewConstantCanon > "$d/c.txt" 2>&1 || true
if grep -q ": OK:" "$d/c.txt"; then got=true; else got=false; fi
[ "$got" = "$want" ] && echo "ok: constCanon verdict $got" || bad "constCanon: leanto check says ok=$got, Lean says ok=$want"
grep -q 'constCanon: FAIL symmetry audit' "$d/c.txt" || bad "constCanon was not caught by the symmetry audit"
[ $fail = 0 ] || { cat "$d/c.txt"; exit 1; }
