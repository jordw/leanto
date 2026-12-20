#!/usr/bin/env bash
# Raft log replication (`Examples.RaftLogMachine`) under `leanto check`:
#   bash tests/machine/raftlog.sh
# `raftLog` (3 nodes, 2 timeouts, 1 request, symmetry-reduced by node
# permutation) passes every invariant; `raftLogNoUpToDate` (a voter that
# grants without the up-to-date log check) is a `@[leanto_mutant]` of `raftLog` failing `grantRequiresUpToDate`
# with a counterexample lifted to a run of the unreduced machine, so the
# CLI exits 0. The counts are Lean's: tests/machine/RaftLogAnswers.lean
# (run compiled) prints the plain machine's, the explorer's and the
# reduced searches at the same bounds and checks the plain machine
# against the explorer transition by transition; this script compares
# requires plain = explorer and the CLI's reduced count < plain.
# Nothing expected is typed here.
set -euo pipefail
. tests/lanes/lib.sh
d="$(mktemp -d -t leanto-raftlog.XXXXXX)"; trap 'rm -rf "$d"' EXIT
fail=0
bad() { echo "FAIL: $*"; fail=1; }
(cd dev && lake build -q Examples.RaftLogMachine Examples.RaftLogSymmetry)
(cd dev && lake env lean --run ../tests/machine/RaftLogAnswers.lean) > "$d/lean.txt"
(cd dev && lake env lean --run ../tests/machine/RaftLogHeartbeatAnswers.lean) > "$d/lean-h1.txt"
if leanto --root .. check Examples.RaftLogMachine > "$d/cli.txt" 2> "$d/cli.err"; then code=0; else code=$?; fi
[ "$code" -eq 0 ] || { bad "exit $code, want 0 (the mutant fails grantRequiresUpToDate as expected)"; cat "$d/cli.txt" "$d/cli.err"; }
grep -q 'raftLog: OK' "$d/cli.txt" || bad "raftLog did not pass"
grep -q 'symmetry proved: Examples.RaftLogSymmetry.raftLog_isSymmetryOnFast' "$d/cli.txt" || bad "raftLog did not skip its audit via the proved symmetry"
grep -q 'raftLogNoUpToDate: FAIL invariant "grantRequiresUpToDate"' "$d/cli.txt" || bad "the mutant did not fail grantRequiresUpToDate"
grep -q 'raftLogNoUpToDate: mutant of Examples.RaftLogMachine.raftLog: FAILS as expected' "$d/cli.txt" || bad "mutant verdict missing"
grep -q 'trace lifted to a run of the unreduced machine and re-checked' "$d/cli.txt" || bad "the mutant's trace was not lifted"
read -r plain explorer agree < <(sed -n 's/^plain=\([0-9]*\) explorer=\([0-9]*\) agree=\(true\|false\).*$/\1 \2 \3/p' "$d/lean.txt")
[ -n "${plain:-}" ] || { bad "no counts line from Lean"; cat "$d/lean.txt"; }
[ "${agree:-}" = "true" ] || bad "plain machine disagrees with the explorer (see RaftLogAnswers.lean)"
[ "$plain" = "$explorer" ] || bad "plain $plain states, explorer $explorer"
cliReduced="$(sed -n 's/.*raftLog: OK: \([0-9]*\) states.*/\1/p' "$d/cli.txt")"
[ -n "$cliReduced" ] && [ "$cliReduced" -lt "$plain" ] || bad "reduced ${cliReduced:-?} states, not fewer than plain $plain"
read -r plainH1 redH1 okH1 < <(sed -n 's/^plain=\([0-9]*\) reduced=\([0-9]*\) ok=\(true\|false\).*$/\1 \2 \3/p' "$d/lean-h1.txt")
[ -n "${plainH1:-}" ] || { bad "no heartbeat counts line from Lean"; cat "$d/lean-h1.txt"; }
[ "${okH1:-}" = "true" ] || bad "heartbeat machine did not pass in Lean"
cliH1="$(sed -n 's/.*raftLogHeartbeat: OK: \([0-9]*\) states.*/\1/p' "$d/cli.txt")"
[ "$cliH1" = "$redH1" ] || bad "heartbeat: CLI ${cliH1:-?} states, Lean $redH1"
[ -n "${redH1:-}" ] && [ "$redH1" -lt "$plainH1" ] || bad "heartbeat reduced $redH1 not fewer than plain $plainH1"
grep -q 'raftLogHeartbeat: OK' "$d/cli.txt" || bad "raftLogHeartbeat did not pass"
[ $fail = 0 ] || { cat "$d/cli.txt"; cat "$d/lean.txt"; cat "$d/lean-h1.txt"; exit 1; }
cat "$d/lean.txt"
echo "raft log: $cliReduced states reduced against $plain plain (= explorer); no-up-to-date mutant fails grantRequiresUpToDate as expected with a lifted trace; heartbeat bounds: $cliH1 states reduced against $plainH1 plain"
