#!/usr/bin/env bash
# A stale build output must never stand in for a machine's proof module:
#   bash tests/machine/symstale.sh
# `symStale` (tests/fixtures/machine/MachineSymStale.lean) names a
# `provedSymmetry` under the namespace `Fixtures.MachineSymStaleOld`. The
# test plants an `.olean` of a module of that name (what a module that was
# since moved leaves in the build tree), declaring the same `marker`.
# `leanto check` and `leanto machines --run-one` (what `machines check`
# runs per machine) must refuse the machine, saying why: exit 1, REFUSED,
# the stale module named, nothing reported OK, no uncaught import error.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-symstale.XXXXXX)"
lib=/work/dev/.lake/build/lib/lean/Fixtures
stale="$lib/MachineSymStaleOld"
cleanup() { rm -f "$stale".olean "$stale".ilean; rmdir "$lib" 2>/dev/null || true; rm -rf "$d"; }
trap cleanup EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
mod=tests.fixtures.machine.MachineSymStale
dev_build "$mod"
mkdir -p "$d/src" "$lib"
cat > "$d/src/MachineSymStaleOld.lean" <<'LEAN'
namespace Fixtures.MachineSymStaleOld
def marker : Nat := 1
end Fixtures.MachineSymStaleOld
LEAN
(cd /work/dev && lake env lean --root="$d/src" -o "$stale.olean" -i "$stale.ilean" "$d/src/MachineSymStaleOld.lean") \
  || { bad "could not build the stale module"; exit 1; }
want='Fixtures.MachineSymStaleOld.symStale: REFUSED'
check_refused() { # <label> <out> <err> <code>
  [ "$4" -eq 1 ] || bad "$1: exit $4, want 1"
  grep -q "$want" "$2" || bad "$1: machine was not refused"
  grep -q 'MachineSymStaleOld.olean' "$2" || bad "$1: the refusal does not name the stale module"
  grep -q 'stale build output' "$2" || bad "$1: the refusal does not say why"
  grep -q ': OK' "$2" && bad "$1: reported OK"
  grep -q 'uncaught exception' "$2" "$3" && bad "$1: uncaught exception"
  true
}
if leanto --root .. check "$mod" > "$d/check.txt" 2> "$d/check.err"; then code=0; else code=$?; fi
check_refused "leanto check" "$d/check.txt" "$d/check.err" "$code"
if leanto --root .. machines --run-one "$mod" Fixtures.MachineSymStaleOld.symStale > "$d/one.txt" 2> "$d/one.err"; then code=0; else code=$?; fi
check_refused "machines --run-one" "$d/one.txt" "$d/one.err" "$code"
[ $fail = 0 ] || { cat "$d/check.txt" "$d/check.err" "$d/one.txt" "$d/one.err"; exit 1; }
echo "stale module of the proof's namespace: machine refused (check and machines), stale module named"
