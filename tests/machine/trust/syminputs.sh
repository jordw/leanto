#!/usr/bin/env bash
# The symmetry audit compares inputs with `==`, not their JSON
# (tests/machine/trust/project/Machines/SymInputs/Machine.lean):
#   bash tests/machine/trust/syminputs.sh
# `Button`'s two constructors both encode as `null`. `swapped` lists only
# input a, but its audited swap sends a to b: the inputs list is not closed
# under the symmetry, so the reduced search must not report it OK (its plain
# run fails the invariant). `closed` lists both and still passes. The verdict
# texts are what Lean prints for the same checks (tests/machine/trust/SymInputsAnswers.lean);
# both commands, compiled and under LEANTO_INTERPRET=1.
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-trust.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-trustsym.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/trust/project/." "$proj/"
sed -i "s|path = \"../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
(cd "$proj" && lake build MachinesTrust) > "$d/build.log" 2>&1 || { echo "FAIL: fixture build"; cat "$d/build.log"; exit 1; }
(cd "$proj" && lake env lean "$root/tests/machine/trust/SymInputsAnswers.lean") > "$d/lean.txt" 2> "$d/lean.err" \
  || { echo "FAIL: Lean evaluation"; cat "$d/lean.err"; exit 1; }
fail=0
bad() { echo "FAIL: $*"; fail=1; }
Y=Machines.SymInputs.Machine
section() { awk -v m="== $1 ==" 'found && /^== .* ==$/ {exit} found {print} $0 == m {found=1}' "$d/lean.txt"; }
section swapped | grep -q ': OK' && bad "Lean itself reports swapped OK"
section swapped | grep -q 'FAIL symmetry audit' || bad "Lean does not fail swapped's symmetry audit"
section swappedPlain | grep -q 'FAIL invariant' || bad "plain swapped does not fail its invariant"
section closed | grep -q ': OK' || bad "Lean does not report closed OK"
section closedPlain | grep -q ': OK' || bad "plain closed is not OK"
for mode in compiled interpreted; do
  if [ $mode = interpreted ]; then export LEANTO_INTERPRET=1; else unset LEANTO_INTERPRET; fi
  leanto --root "$proj" check $Y > "$d/$mode.check.txt" 2> "$d/c.err"; code=$?
  [ "$code" = 1 ] || bad "$mode leanto check: exit $code, want 1"
  leanto --root "$proj" machines check > "$d/$mode.machines.txt" 2> "$d/m.err"; code=$?
  [ "$code" = 1 ] || bad "$mode machines check: exit $code, want 1"
  for f in check machines; do
    out="$d/$mode.$f.txt"
    grep -q "^$Y\.swapped: OK" "$out" && bad "$mode $f: swapped reported OK"
    grep -q "^$Y\.swapped: FAIL symmetry audit" "$out" || bad "$mode $f: swapped did not fail the symmetry audit"
    grep -qxF -f <(section swapped) "$out" || bad "$mode $f: swapped's text is not Lean's"
    grep -qxF -f <(section closed) "$out" || bad "$mode $f: closed's text is not Lean's"
  done
done
unset LEANTO_INTERPRET
[ $fail = 0 ] || { echo "--- check"; cat "$d/compiled.check.txt"; echo "--- machines"; cat "$d/compiled.machines.txt"; exit 1; }
echo "syminputs: inputs closed under a symmetry by ==, not by JSON: swapped fails the audit, closed passes; both commands, compiled and interpreted"
