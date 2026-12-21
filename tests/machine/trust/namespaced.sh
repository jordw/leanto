#!/usr/bin/env bash
# A machine whose step is `implemented_by` in a declaration under `namespace Std` (or `_root_.Std`)
# of a project module is refused: the gate decides by the declaring module,
# never by name prefix (tests/machine/trust/namespaced):
#   bash tests/machine/trust/namespaced.sh
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-namespaced.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-namespaced.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/trust/namespaced/." "$proj/"
sed -i "s|path = \"../../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
(cd "$proj" && lake build MachinesNamespaced) > "$d/build.log" 2>&1 || { echo "FAIL: fixture build"; cat "$d/build.log"; exit 1; }
gaps=0
leanto --root "$proj" check Machines.Namespaced.Machine > "$d/check.txt" 2> "$d/check.err"; ccode=$?
leanto --root "$proj" machines check > "$d/machines.txt" 2> "$d/machines.err"; mcode=$?
echo "--- leanto check (exit $ccode)"; cat "$d/check.txt" "$d/check.err"
echo "--- leanto machines check (exit $mcode)"; cat "$d/machines.txt"
for f in check machines; do
  for m in namespacedRec inNamespace inRoot; do
    if grep -qE "^Machines\.Namespaced\.$m: REFUSED: .*implemented_by" "$d/$f.txt"; then echo "sound: $f refuses $m"
    else echo "GAP: $f does not refuse $m"; gaps=$((gaps+1)); fi
  done
done
echo "$gaps open gap(s)"
[ "$gaps" = 0 ] && [ "$ccode" = 1 ]
