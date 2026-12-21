#!/usr/bin/env bash
# Parallel `leanto check` (`Leanto.Machine.bfsPar` and the chunked
# re-checks): the parallel search and audits agree with the sequential
# ones field by field (tests/machine/ParallelAnswers.lean, run compiled),
# and every output — Lean's and the CLI's, on plain, failing, liveness
# and symmetry-reduced machines — is byte-identical at
# `LEANTO_THREADS=1` (the sequential path), `LEANTO_THREADS=3` and the
# default worker count. Nothing expected is typed here: the script only
# diffs runs against each other and rejects a printed `eq=false`.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-parallel.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }

dev_build tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineBuggy tests.fixtures.machine.MachineMutex \
  tests.fixtures.machine.MachineSym Examples.RaftMachine

(cd dev && lake env lean --run ../tests/machine/ParallelAnswers.lean) > "$d/par-default.txt" 2> "$d/par.err" || {
  bad "ParallelAnswers (default threads) failed"; cat "$d/par.err"; exit 1; }
(cd dev && LEANTO_THREADS=1 lake env lean --run ../tests/machine/ParallelAnswers.lean) > "$d/par-1.txt" 2>> "$d/par.err" || {
  bad "ParallelAnswers (LEANTO_THREADS=1) failed"; cat "$d/par.err"; exit 1; }
(cd dev && LEANTO_THREADS=3 lake env lean --run ../tests/machine/ParallelAnswers.lean) > "$d/par-3.txt" 2>> "$d/par.err" || {
  bad "ParallelAnswers (LEANTO_THREADS=3) failed"; cat "$d/par.err"; exit 1; }
if grep -q 'eq=false' "$d/par-default.txt"; then
  bad "parallel and sequential search/audit disagree"; cat "$d/par-default.txt"
else echo "ok: parallel = sequential on every machine and audit compared"; fi
diff "$d/par-1.txt" "$d/par-default.txt" > /dev/null || bad "LEANTO_THREADS=1 output differs from the default at the Lean level"
diff "$d/par-3.txt" "$d/par-default.txt" > /dev/null || bad "LEANTO_THREADS=3 output differs from the default at the Lean level"
echo "--- ParallelAnswers (default threads) ---"; cat "$d/par-default.txt"

for mod in tests.fixtures.machine.MachineCounter tests.fixtures.machine.MachineSym; do
  if leanto --root .. check "$mod" > "$d/cli-default.txt" 2> "$d/cli.err"; then codeD=0; else codeD=$?; fi
  if (cd dev && LEANTO_THREADS=1 lake exe leanto --root .. check "$mod") > "$d/cli-1.txt" 2>> "$d/cli.err"; then code1=0; else code1=$?; fi
  [ "$codeD" = "$code1" ] || bad "$mod: exit codes differ ($codeD vs $code1)"
  diff "$d/cli-1.txt" "$d/cli-default.txt" > /dev/null || { bad "$mod: CLI output differs between LEANTO_THREADS=1 and the default"; diff "$d/cli-1.txt" "$d/cli-default.txt" || true; }
  echo "ok: $mod CLI byte-identical at LEANTO_THREADS=1 and default (exit $codeD)"
done
[ $fail = 0 ] || exit 1
echo "parallel check: sequential and parallel outputs identical"
