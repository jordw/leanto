#!/usr/bin/env bash
# The trust gate refuses a step whose `implemented_by` target is named like a
# `partial def`'s (`<n>._unsafe_rec`) but is the project's own, and one declared
# under `namespace Std` in a project module (tests/machine/trust/forged):
#   bash tests/machine/trust/forged.sh
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-forged.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-forged.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/trust/forged/." "$proj/"
sed -i "s|path = \"../../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
(cd "$proj" && lake build MachinesForged) > "$d/build.log" 2>&1 || { echo "FAIL: fixture build"; cat "$d/build.log"; exit 1; }
gaps=0
leanto --root "$proj" check Machines.Forged.Machine > "$d/check.txt" 2> "$d/check.err"; ccode=$?
leanto --root "$proj" machines check > "$d/machines.txt" 2> "$d/machines.err"; mcode=$?
echo "--- leanto check (exit $ccode)"; cat "$d/check.txt" "$d/check.err"
echo "--- leanto machines check (exit $mcode)"; cat "$d/machines.txt"
for f in check machines; do
  for m in forgedRec inNamespace inRoot; do
    if grep -qE "^Machines\.Forged\.$m: REFUSED: .*implemented_by" "$d/$f.txt"; then echo "sound: $f refuses $m"
    else echo "GAP: $f does not refuse $m"; gaps=$((gaps+1)); fi
  done
done
echo "$gaps open gap(s)"
[ "$gaps" = 0 ] && [ "$ccode" = 1 ]
