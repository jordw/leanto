#!/usr/bin/env bash
# `leanto check`'s compiled cache (Leanto/Machine/Compiled.lean) must key on the
# modules' `.olean` and the toolchain, and must refuse a stale object:
#   bash tests/machine/compiled-stale.sh
# The expected stdout and exit code are the forced-interpreter run's
# (Lean evaluating the same module), never typed here.
# 1. Baseline: compiled and interpreter runs agree, no fallback note.
# 2. Stale object: the module's compiled object is made older than its
#    `.olean` (as a leftover from another build would be); the check
#    must notice, fall back to the interpreter with a note, and still
#    print the interpreter's output at the interpreter's exit code.
# 3. Changed `.olean`: the `.olean.hash` Lake wrote is changed (as a
#    rebuild of the module would); the check must not reuse the cached
#    library — a new `machines-*.so` appears — and the output is again
#    the interpreter's.
# 4. Two concurrent checks from an empty cache both succeed with the
#    interpreter's output (per-run intermediate object names).
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-compiled-stale.XXXXXX)"
fail=0
bad() { echo "FAIL: $*"; fail=1; }
ok() { echo "ok: $*"; }

build=/work/dev/.lake/build
cache="$build/leanto-check"
mod=tests.fixtures.machine.MachineCounter
olean="$build/lib/lean/tests/fixtures/machine/MachineCounter.olean"
cobj="$build/ir/tests/fixtures/machine/MachineCounter.c"
oobj="$build/ir/tests/fixtures/machine/MachineCounter.c.o.export"
hashfile="$olean.hash"
saved_hash=""
restore() {
  # put the build artefacts back as they were (content untouched, mtimes now)
  [ -n "$saved_hash" ] && printf '%s' "$saved_hash" > "$hashfile" || true
  touch "$cobj" "$olean" 2>/dev/null || true
  [ -f "$oobj" ] && touch "$oobj" || true
  rm -rf "$d"
}
trap restore EXIT

dev_build "$mod"
[ -f "$cobj" ] || { echo "FAIL: no C object at $cobj"; exit 1; }
[ -f "$hashfile" ] || { echo "FAIL: no olean hash at $hashfile"; exit 1; }
saved_hash="$(cat "$hashfile")"

if LEANTO_INTERPRET=1 leanto --root .. check "$mod" > "$d/want.txt" 2> "$d/want.err"; then want_code=0; else want_code=$?; fi

# 1. baseline
if leanto --root .. check "$mod" > "$d/base.txt" 2> "$d/base.err"; then base_code=0; else base_code=$?; fi
if [ "$base_code" != "$want_code" ] || ! cmp -s "$d/base.txt" "$d/want.txt"; then
  bad "baseline: compiled run differs from the interpreter's"
elif grep -q "note: the machines' steps run in the interpreter" "$d/base.err"; then
  bad "baseline: compiled run fell back: $(cat "$d/base.err")"
else ok "baseline: compiled run agrees with the interpreter, no fallback"; fi

# 2. stale object (older than its .olean): notice and fall back
touch -d '2001-01-01 00:00:00' "$cobj"
[ -f "$oobj" ] && touch -d '2001-01-01 00:00:00' "$oobj" || true
touch "$olean"
if leanto --root .. check "$mod" > "$d/stale.txt" 2> "$d/stale.err"; then stale_code=0; else stale_code=$?; fi
if [ "$stale_code" != "$want_code" ] || ! cmp -s "$d/stale.txt" "$d/want.txt"; then
  bad "stale: output is not the interpreter's (exit $stale_code, want $want_code)"; cat "$d/stale.txt"
elif ! grep -F -q "older than its .olean" "$d/stale.err"; then
  bad "stale: no stale-object note on stderr"; cat "$d/stale.err"
else ok "stale object refused: interpreter fallback, output is Lean's"; fi
touch "$cobj"
[ -f "$oobj" ] && touch "$oobj" || true

# 3. changed .olean: the cached library must not be reused
before="$(ls "$cache"/machines-*.so 2>/dev/null | sort || true)"
printf '0000000000000000\n' > "$hashfile"
if leanto --root .. check "$mod" > "$d/rekey.txt" 2> "$d/rekey.err"; then rekey_code=0; else rekey_code=$?; fi
after="$(ls "$cache"/machines-*.so 2>/dev/null | sort || true)"
printf '%s' "$saved_hash" > "$hashfile"
if [ "$rekey_code" != "$want_code" ] || ! cmp -s "$d/rekey.txt" "$d/want.txt"; then
  bad "rekeyed: output is not the interpreter's (exit $rekey_code, want $want_code)"; cat "$d/rekey.txt"
elif grep -q "note: the machines' steps run in the interpreter" "$d/rekey.err"; then
  bad "rekeyed: run fell back: $(cat "$d/rekey.err")"
elif [ "$before" = "$after" ]; then
  bad "rekeyed: no new library in $cache (stale cache reused)"
else ok "changed .olean hash: new library linked, output is Lean's"; fi

# 4. concurrent runs from an empty cache
rm -f "$cache"/machines-*.so
leanto --root .. check "$mod" > "$d/p1.txt" 2> "$d/p1.err" & p1=$!
leanto --root .. check "$mod" > "$d/p2.txt" 2> "$d/p2.err" & p2=$!
c1=0; wait $p1 || c1=$?
c2=0; wait $p2 || c2=$?
if [ "$c1" != "$want_code" ] || [ "$c2" != "$want_code" ] || \
   ! cmp -s "$d/p1.txt" "$d/want.txt" || ! cmp -s "$d/p2.txt" "$d/want.txt"; then
  bad "concurrent: outputs differ from the interpreter's (exits $c1, $c2)"
elif grep -q "note: the machines' steps run in the interpreter" "$d/p1.err" "$d/p2.err"; then
  bad "concurrent: a run fell back: $(cat "$d/p1.err" "$d/p2.err")"
else ok "concurrent runs from an empty cache agree with the interpreter"; fi

[ $fail = 0 ] || exit 1
echo "compiled stale: objects older than their .olean are refused; cache keys on the .olean; concurrent runs agree"
