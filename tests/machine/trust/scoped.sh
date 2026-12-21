#!/usr/bin/env bash
# A machine whose instances are `scoped` (tests/machine/trust/project/Machines/ScopedTrust):
#   bash tests/machine/trust/scoped.sh
# `scopedLossyBeq`'s BEq/Hashable/LawfulBEq (a sorry-built LawfulBEq, every state
# equal) are `scoped` and open only at its declaration. The gate must judge the
# instances the machine's entry captured, not the ones the checking environment
# finds, so both `leanto check` and `leanto machines check` refuse it, compiled
# and under LEANTO_INTERPRET=1.
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-trust.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-trustscoped.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/trust/project/." "$proj/"
sed -i "s|path = \"../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
(cd "$proj" && lake build MachinesTrust) > "$d/build.log" 2>&1 || { echo "FAIL: fixture build"; cat "$d/build.log"; exit 1; }
fail=0
bad() { echo "FAIL: $*"; fail=1; }
S=Machines.ScopedTrust.Machine
for mode in compiled interpreted; do
  if [ $mode = interpreted ]; then export LEANTO_INTERPRET=1; else unset LEANTO_INTERPRET; fi
  leanto --root "$proj" check $S > "$d/$mode.check.txt" 2> "$d/c.err"; code=$?
  [ "$code" = 1 ] || bad "$mode leanto check: exit $code, want 1"
  leanto --root "$proj" machines check > "$d/$mode.machines.txt" 2> "$d/m.err"; code=$?
  [ "$code" = 1 ] || bad "$mode machines check: exit $code, want 1"
  for f in check machines; do
    out="$d/$mode.$f.txt"
    grep -E "^$S\.scopedLossyBeq: REFUSED: .*LawfulBEq.*sorry" "$out" > /dev/null \
      || bad "$mode $f: scopedLossyBeq not refused for its sorry-built LawfulBEq"
    grep -q "^$S\.scopedLossyBeq: OK" "$out" && bad "$mode $f: scopedLossyBeq reported OK"
  done
done
unset LEANTO_INTERPRET
[ $fail = 0 ] || { echo "--- check"; cat "$d/compiled.check.txt"; echo "--- machines"; cat "$d/compiled.machines.txt"; exit 1; }
echo "scoped: a machine declared with scoped instances is refused for the instances it captured; both commands, compiled and interpreted"
