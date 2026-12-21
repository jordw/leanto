#!/usr/bin/env bash
# Edit a helper module a machine's step uses, rebuild ONLY that module (the
# machine's own module is not rebuilt), and run `leanto check`: the compiled
# run must warn (stderr) that the build is stale (the machine's .olean is older
# than its import's: left alone, both runs would check the old definitions).
# leanto rebuilds what it reads first, so the run after the partial rebuild
# must already give the full rebuild's answer (not v1's) with no warning, compiled
# and interpreted
# (tests/machine/partial/project):
#   bash tests/machine/partial.sh
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-partial.XXXXXX)}"
. tests/lanes/lib.sh
set +e
root="$PWD"
d="$(mktemp -d -t leanto-partial.XXXXXX)"; trap 'rm -rf "$d"' EXIT
proj="$d/project"; mkdir -p "$proj"
cp -R "$root/tests/machine/partial/project/." "$proj/"
sed -i "s|path = \"../../../..\"|path = \"$root\"|" "$proj/lakefile.toml"
cp "$root/lean-toolchain" "$proj/lean-toolchain"
gaps=0
run() { # tag: compiled and interpreted outputs
  leanto --root "$proj" check Machines.Partial.Machine > "$d/$1.c.txt" 2> "$d/$1.c.err"; echo $? >> "$d/$1.c.txt"
  LEANTO_INTERPRET=1 leanto --root "$proj" check Machines.Partial.Machine > "$d/$1.i.txt" 2> "$d/$1.i.err"; echo $? >> "$d/$1.i.txt"
  # timings differ run to run: compare without them
  sed -i -E 's/[0-9.]+s//g' "$d/$1.c.txt" "$d/$1.i.txt"
}
(cd "$proj" && lake build MachinesPartial) > "$d/build.log" 2>&1 || { echo "FAIL: build"; cat "$d/build.log"; exit 1; }
run v1
cmp -s "$d/v1.c.txt" "$d/v1.i.txt" && echo "ok: v1 compiled = interpreted" || { echo "GAP: v1 differs"; diff "$d/v1.c.txt" "$d/v1.i.txt"; gaps=$((gaps+1)); }
sleep 12   # beyond the stale-object grace, as a real edit would be
sed -i 's/def delta : Nat := 1/def delta : Nat := 3/' "$proj/Machines/Partial/Helper.lean"
(cd "$proj" && lake build Machines.Partial.Helper) > "$d/b2.log" 2>&1 || { echo "FAIL: helper build"; cat "$d/b2.log"; exit 1; }
run v2
if cmp -s "$d/v2.c.txt" "$d/v1.c.txt"; then echo "GAP: partial rebuild: the check still reports the old helper's answer"; gaps=$((gaps+1))
else echo "ok: partial rebuild: the answer changed with the helper"; fi
if cmp -s "$d/v2.c.txt" "$d/v2.i.txt"; then echo "ok: partial rebuild: compiled = interpreted"
else echo "GAP: partial rebuild: compiled differs from the interpreter's"; gaps=$((gaps+1)); fi
(cd "$proj" && lake build MachinesPartial) > "$d/b3.log" 2>&1 || { echo "FAIL: full build"; cat "$d/b3.log"; exit 1; }
run v3
if cmp -s "$d/v3.c.txt" "$d/v2.c.txt"; then echo "ok: the partial rebuild's answer is the full rebuild's"
else echo "GAP: the partial rebuild's answer is not the full rebuild's"; diff "$d/v2.c.txt" "$d/v3.c.txt"; gaps=$((gaps+1)); fi
if cmp -s "$d/v3.c.txt" "$d/v3.i.txt"; then echo "ok: full rebuild: compiled = interpreted"
else echo "GAP: full rebuild: compiled differs from the interpreter's"; gaps=$((gaps+1)); fi
if grep -F -q "stale" "$d/v1.c.err" "$d/v2.c.err" "$d/v2.i.err" "$d/v3.c.err" "$d/v3.i.err"; then echo "GAP: warned about a stale build"; gaps=$((gaps+1)); else echo "ok: no stale-build warning"; fi
echo "--- full rebuild:"; cat "$d/v3.c.txt"
echo "$gaps open gap(s)"
[ "$gaps" = 0 ]
