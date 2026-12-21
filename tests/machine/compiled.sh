#!/usr/bin/env bash
# `leanto check` runs a machine's step as compiled code (Leanto/Machine/Compiled.lean):
#   bash tests/machine/compiled.sh
# For each fixture the compiled run, the forced-interpreter run
# (LEANTO_INTERPRET=1) and the fallback run (no linker available: a note on
# stderr, the interpreter) must print the same stdout and exit with the same
# code; only the fallback prints the note. The compiled run must have left
# its library in the build's leanto-check cache.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-compiled.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
(cd dev && lake build -q tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineBuggy)
cache=/work/dev/.lake/build/leanto-check
for m in tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineBuggy; do
  if leanto --root .. check "$m" > "$d/c.txt" 2> "$d/c.err"; then cc=0; else cc=$?; fi
  if LEANTO_INTERPRET=1 leanto --root .. check "$m" > "$d/i.txt" 2> "$d/i.err"; then ic=0; else ic=$?; fi
  if LEANTO_COMPILED_LEANC=/nonexistent/leanc leanto --root .. check "$m" > "$d/f.txt" 2> "$d/f.err"; then fc=0; else fc=$?; fi
  [ "$cc" = "$ic" ] && [ "$cc" = "$fc" ] || bad "$m: exit codes differ: compiled $cc, interpreter $ic, fallback $fc"
  cmp -s "$d/c.txt" "$d/i.txt" || bad "$m: compiled stdout differs from the interpreter's"
  cmp -s "$d/f.txt" "$d/i.txt" || bad "$m: fallback stdout differs from the interpreter's"
  grep -q "note: the machines' steps run in the interpreter" "$d/c.err" && bad "$m: the compiled run fell back: $(cat "$d/c.err")"
  grep -q "note: the machines' steps run in the interpreter" "$d/f.err" || bad "$m: the fallback run printed no note"
  grep -q "note:" "$d/i.err" && bad "$m: the forced-interpreter run printed a note"
  [ -s "$d/c.txt" ] || bad "$m: no output"
done
ls "$cache"/machines-*.so > /dev/null 2>&1 || bad "no compiled library in $cache"
[ $fail = 0 ] || exit 1
echo "compiled steps: compiled, forced-interpreter and fallback runs print the same stdout and exit codes"
