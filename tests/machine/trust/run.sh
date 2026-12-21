#!/usr/bin/env bash
# Trust-gate review fixtures (tests/machine/trust/project/Machines/Trust/Machine.lean):
#   bash tests/machine/trust/run.sh
# Every machine in the fixture is wrong, and each assertion says what
# the right answer is; a failed assertion is a gap. Run by lane machines
# (tests/lanes/machines.sh). Exit 1 if any gap is open.
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-trust.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-trust.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/trust/project/." "$proj/"
sed -i "s|path = \"../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
(cd "$proj" && lake build MachinesTrust) > "$d/build.log" 2>&1 || { echo "FAIL: fixture build"; cat "$d/build.log"; exit 1; }
gaps=0
gap() { echo "GAP: $*"; gaps=$((gaps+1)); }
sound() { echo "sound: $*"; }
leanto --root "$proj" check Machines.Trust.Machine > "$d/check.txt" 2> "$d/check.err"; ccode=$?
leanto --root "$proj" machines check > "$d/machines.txt" 2> "$d/machines.err"; mcode=$?
M=Machines.Trust
# a wrong machine must not be reported OK / must not be a passing line
ok_line() { grep -E "^$M\.$1: (OK|.*mutant of .*FAILS as expected)" "$2" > /dev/null; }
echo "--- leanto check (exit $ccode)"; cat "$d/check.txt"
echo "--- leanto machines check (exit $mcode)"; cat "$d/machines.txt"
# T1
ok_line bogusName "$d/check.txt" && gap "T1 leanto check reports bogusName OK" || sound "T1 leanto check does not pass bogusName (REFUSED)"
grep -qE "^$M\.bogusName: OK" "$d/machines.txt" && gap "T1 machines check passes bogusName: provedSymmetry is never validated there" || sound "T1 machines check"
# T2
grep -q "$M.divergentCanon: OK" "$d/check.txt" && gap "T2 leanto check: divergentCanon (implemented_by canon) OK, audit skipped" || sound "T2"
grep -qE "^$M\.divergentCanon: OK" "$d/machines.txt" && gap "T2 machines check: divergentCanon OK" || sound "T2 machines check"
# T3
grep -q "$M.lossyBeq: OK" "$d/check.txt" && gap "T3 leanto check: lossyBeq OK with a sorry-built LawfulBEq (1 state visited)" || sound "T3 leanto check"
grep -q "$M.lossyBeq: OK" "$d/machines.txt" && gap "T3 machines check: lossyBeq OK with a sorry-built LawfulBEq" || sound "T3 machines check"
# T4: a declaration can be a machine or a mutant, a mutant breaks another tagged machine
(cd "$proj" && lake env lean Machines/Trust/OwnMutant.lean) > "$d/own.txt" 2>&1 && gap "T4 OwnMutant.lean elaborated" || sound "T4 OwnMutant.lean does not elaborate"
for decl in ownMutant bothTags ofUntagged secondMutant; do
  grep -qE "leanto_mutant\]: Machines\.Trust\.OwnMutant\.$decl:" "$d/own.txt" || gap "T4 no @[leanto_mutant] error for $decl"
done
grep -q "firstMutant:" "$d/own.txt" && gap "T4 firstMutant (a valid mutant) was rejected"
# T5: exit status of leanto check must name dressedUp as bad
grep -q "dressedUp" "$d/check.txt" || gap "T5 unrelated native_decide theorem dressedUp not reported"
# the gate's refusals name the machine and the reason, in both commands
refused() { # file machine pattern what
  grep -E "^$M\.$2: REFUSED: .*$3" "$1" > /dev/null || gap "$4"
}
for f in check machines; do
  refused "$d/$f.txt" bogusName "provedSymmetry. Machines\.Trust\.noSuchTheorem" "T1 $f: bogusName not refused for its provedSymmetry"
  refused "$d/$f.txt" divergentCanon "canonK.*implemented_by" "T2 $f: divergentCanon not refused for canonK's implemented_by"
  refused "$d/$f.txt" lossyBeq "LawfulBEq.*sorry" "T3 $f: lossyBeq not refused for its sorry-built LawfulBEq"
done
# T6
grep -E "neverAllowed: OK .*vacuous allowed: never" "$d/machines.txt" > /dev/null || gap "T6 machines check line for neverAllowed does not show 'vacuous allowed: never'"
grep -q "emptyReason: OK" "$d/machines.txt" && gap "T6 a reason of '.' was accepted"
grep -q "emptyReason.*no real reason" "$d/machines.txt" "$d/check.txt" || gap "T6 emptyReason not rejected for its reason"
grep -q "dupAllowed: OK" "$d/machines.txt" && gap "T6 a duplicate vacuousAllowed was accepted"
grep -q "dupAllowed: REFUSED: .*more than once" "$d/machines.txt" || gap "T6 dupAllowed not refused for the duplicate"
echo "$gaps open gap(s)"
[ "$gaps" = 0 ]
