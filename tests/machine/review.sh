#!/usr/bin/env bash
# Review findings on `leanto check`'s soundness (not in a lane; fails while
# the bugs are there):  bash tests/machine/review.sh
# Each machine is tagged, and has a faithful twin whose verdict Lean prints
# (tests/machine/ReviewAnswers.lean). `leanto check` must give the same verdict.
set -uo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-review.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
dev_build Fixtures.ReviewConstantCanon Fixtures.ReviewLossyBeq
(cd dev && lake env lean ../tests/machine/ReviewAnswers.lean) > "$d/lean.txt"
for k in constCanon lossy; do
  want="$(sed -n "s/^$k truth ok=\(.*\)$/\1/p" "$d/lean.txt")"
  [ -n "$want" ] || { bad "Lean printed no answer for $k"; continue; }
  mod=Fixtures.Review$([ $k = lossy ] && echo LossyBeq || echo ConstantCanon)
  leanto --root .. check "$mod" > "$d/$k.txt" 2>&1 || true
  if grep -q ": OK:" "$d/$k.txt"; then got=true; else got=false; fi
  [ "$got" = "$want" ] && echo "ok: $k verdict $got" || bad "$k: leanto check says ok=$got, Lean says ok=$want"
done
[ $fail = 0 ] || exit 1
