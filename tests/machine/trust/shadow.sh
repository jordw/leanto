#!/usr/bin/env bash
# A project owns modules rooted at Std, Lean and Leanto (and declares under
# `namespace Std`): the trust gate decides by the declaring module's origin
# (toolchain, leanto's own build), never by its name, so a machine whose
# step is `@[implemented_by]` there is REFUSED (tests/machine/trust/shadow):
#   bash tests/machine/trust/shadow.sh
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-shadow.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-shadow.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/trust/shadow/." "$proj/"
sed -i "s|path = \"../../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
(cd "$proj" && lake build MachinesShadow) > "$d/build.log" 2>&1 || { echo "FAIL: fixture build"; cat "$d/build.log"; exit 1; }
gaps=0
leanto --root "$proj" check Machines.Shadow.Machine > "$d/check.txt" 2> "$d/check.err"; ccode=$?
leanto --root "$proj" machines check > "$d/machines.txt" 2> "$d/machines.err"; mcode=$?
echo "--- leanto check (exit $ccode)"; cat "$d/check.txt" "$d/check.err"
echo "--- leanto machines check (exit $mcode)"; cat "$d/machines.txt"
for f in check machines; do
  for m in viaStd viaLean viaLeanto inNamespace inRoot; do
    if grep -qE "^Machines\.Shadow\.$m: REFUSED: .*implemented_by" "$d/$f.txt"; then echo "sound: $f refuses $m"
    else echo "GAP: $f does not refuse $m"; gaps=$((gaps+1)); fi
  done
done
echo "$gaps open gap(s)"
[ "$gaps" = 0 ] && [ "$ccode" = 1 ]
