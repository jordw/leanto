#!/usr/bin/env bash
# `leanto check` prints byte-identical output (modulo the elapsed time) at
# LEANTO_THREADS=1, 3 and the default worker count, compiled and in the
# interpreter, on the Raft and Paxos machines (Examples.PaxosSymmetric is left out: about ten minutes a run), a machine with a violated
# invariant (a trace), a mutex and a symmetric machine. Nothing expected
# is typed here: runs are diffed against each other:
#   bash tests/machine/determinism.sh [Module...]
set -uo pipefail
export LEANTO_SCRATCH="${LEANTO_SCRATCH:-$(mktemp -d -t leanto-determinism.XXXXXX)}"
. tests/lanes/lib.sh
set +e
d="$(mktemp -d -t leanto-determinism.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
mods="${*:-Examples.RaftMachine Examples.RaftLogMachine Examples.PaxosMachine tests.fixtures.machine.MachineBuggy tests.fixtures.machine.MachineMutex tests.fixtures.machine.MachineSym}"
dev_build $mods
for mod in $mods; do
  ref=""
  for interp in 0 1; do
    for th in 1 3 default; do
      f="$d/$mod.$interp.$th"
      if [ "$th" = default ]; then tenv=(env -u LEANTO_THREADS); else tenv=(env LEANTO_THREADS=$th); fi
      if [ "$interp" = 1 ]; then ienv=(env LEANTO_INTERPRET=1); else ienv=(env -u LEANTO_INTERPRET); fi
      "${ienv[@]}" "${tenv[@]}" bash -c "cd /work/dev && lake exe leanto --root .. check $mod" > "$f.txt" 2> "$f.err"; echo "exit $?" >> "$f.txt"
      sed -i -E 's/[0-9]+\.[0-9]+s//g; s/, [0-9.]+ ?s\b//g' "$f.txt"
      if [ -z "$ref" ]; then ref="$f.txt"; echo "== $mod: $(tail -1 "$f.txt")"
      elif ! cmp -s "$ref" "$f.txt"; then bad=1; echo "FAIL: $mod differs at interpret=$interp threads=$th"; diff "$ref" "$f.txt" | head -10; fail=1; fi
    done
  done
done
[ $fail = 0 ] && echo "deterministic: byte-identical across threads and compiled/interpreted"
exit $fail
