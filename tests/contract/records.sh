#!/bin/bash
# Explored models in the contract (M2, proposals/rpc-interface.md, tests/contract/):
#   bash tests/contract/records.sh <ct>      (from tests/lanes/build.sh, in /work)
# Records Fixtures.ContractExplore's models and Examples.Explore.Paxos with
# `leanto explore --record`, reads them with `leanto contract --records`, and
# writes what it printed to <ct>/records (compared with
# tests/contract/records-snapshots by the lane). Also checks, by failing:
# a record whose source changed, one from another leanto version, a tampered
# one, none (no record: no explored line), `--check` on each.
set -euo pipefail
ct="${1:?usage: bash tests/contract/records.sh <ct>}"
. tests/lanes/lib.sh
r="$ct/records"; rm -rf "$r"; mkdir -p "$r/rec"
FX=Fixtures.ContractExplore
rec() { leanto --root .. explore "$@"; }
rec $FX counter --record "$r/rec/counter.json" > "$r/explore-counter.txt"
# a violated invariant is recorded and fails the run, like `check`
if rec $FX runaway --record "$r/rec/runaway.json" > "$r/explore-runaway.txt"; then
  echo "records: a violated invariant did not fail --record" >&2; exit 1; fi
rec $FX unrecorded --record "$r/unrecorded.json" > /dev/null   # outside rec/: not read
rec Examples.Explore.Paxos paxos --nodes 2 --proposers 1 --record "$r/rec-paxos/paxos.json" > "$r/explore-paxos.txt"
contract() { leanto --root "$1" contract "${@:2}"; }
# the contract with and without the records
contract .. $FX --proofs $FX --md > "$r/without.md"
contract .. $FX --proofs $FX --records "$r/rec" --md > "$r/with.md"
contract .. $FX --proofs $FX --records "$r/rec" > "$r/with.json"
grep -q "explored within bounds" "$r/without.md" && { echo "records: explored without a record" >&2; exit 1; }
# tick: explored from counter (through counterStep); tickBad: the violated record adds nothing
grep -A4 '^## `Fixtures.ContractExplore.tick`' "$r/with.md" | grep -q "explored within bounds: counter atMostThree" \
  || { echo "records: tick is not explored" >&2; exit 1; }
if grep -A4 '^## `Fixtures.ContractExplore.tickBad`' "$r/with.md" | grep -q explored; then
  echo "records: a violated model made tickBad explored" >&2; exit 1; fi
if grep -A4 '^## `Fixtures.ContractExplore.other`' "$r/with.md" | grep -q explored; then
  echo "records: an unrecorded model made other explored" >&2; exit 1; fi
# the generated doc block carries it, in a language
leanto --root .. gen $FX --to ts --out "$r/gen-ts" --proofs $FX --records "$r/rec" > /dev/null
grep -q "explored within bounds: counter atMostThree" "$r/gen-ts/Fixtures/ContractExplore.ts" \
  || { echo "records: the doc block has no explored line" >&2; exit 1; }
# a real example: Paxos's step is explored (Specs.Paxos/Proofs.Paxos prove the rest)
contract .. Examples.Paxos --proofs Specs.Paxos Proofs.Paxos Proofs.PaxosStable --records "$r/rec-paxos" --md \
  | sed -n '/^## `Examples.Paxos.step`/,/^## /p' | head -n -1 > "$r/paxos-step.md"
grep -q "explored within bounds: paxos agreement" "$r/paxos-step.md" || { echo "records: Paxos step is not explored" >&2; exit 1; }
# --check: current records pass
rec --check "$r/rec" "$r/rec-paxos" > "$r/check-current.txt"
leanto --root .. gen $FX --to ts --out "$r/gen-ts" --proofs $FX --records "$r/rec" --check > /dev/null
# stale: the source changed since the run (a copy of the project root with the fixture edited)
mkdir -p "$r/root/Fixtures"; cp Fixtures/ContractExplore.lean "$r/root/Fixtures/"
echo "-- changed" >> "$r/root/Fixtures/ContractExplore.lean"
cp lean-toolchain "$r/root/"
# the source was edited but not built: the run would explore the old build, so
# --record refuses and writes nothing (the record would read as current)
if leanto --root "$r/root" explore $FX counter --record "$r/unbuilt.json" > /dev/null 2> "$r/unbuilt.err"; then
  echo "records: --record ran on a build older than its source" >&2; exit 1; fi
grep -q 'was built from another version of' "$r/unbuilt.err" \
  || { echo "records: --record failed on an unbuilt edit, but not for that:" >&2; cat "$r/unbuilt.err" >&2; exit 1; }
[ ! -e "$r/unbuilt.json" ] || { echo "records: --record wrote a record of an unbuilt edit" >&2; exit 1; }
rm -f "$r/unbuilt.err"
# Baselines without records: a stale record is ignored, so the contract and the
# blocks generated with one are exactly these, and a --check against them can
# fail only because the record is stale (checked: they pass with no records).
contract .. $FX --proofs $FX > "$r/without.json"
leanto --root .. gen $FX --to ts --out "$r/gen-plain" --proofs $FX > /dev/null
contract .. $FX --proofs $FX --check "$r/without.json" > /dev/null
leanto --root .. gen $FX --to ts --out "$r/gen-plain" --proofs $FX --check > /dev/null
stale() { # <name> <root> <records...>: --check must fail and say why; the contract must not list it
  local name="$1" root="$2"; shift 2
  if leanto --root "$root" explore --check "$@" > "$r/$name.txt" 2>&1; then echo "records: $name: --check passed" >&2; exit 1; fi
  if leanto --root "$root" contract $FX --proofs $FX --records "$@" --check "$r/without.json" > "$r/$name-contract.txt" 2>&1; then
    echo "records: $name: contract --check passed on a stale record" >&2; exit 1; fi
  grep -q ': stale: ' "$r/$name-contract.txt" || { echo "records: $name: contract --check failed, but not on the stale record:" >&2; cat "$r/$name-contract.txt" >&2; exit 1; }
  if leanto --root "$root" gen $FX --to ts --out "$r/gen-plain" --proofs $FX --records "$@" --check > "$r/$name-gen.txt" 2>&1; then
    echo "records: $name: gen --check passed on a stale record" >&2; exit 1; fi
  grep -q ': stale: ' "$r/$name-gen.txt" || { echo "records: $name: gen --check failed, but not on the stale record:" >&2; cat "$r/$name-gen.txt" >&2; exit 1; }
  contract "$root" $FX --proofs $FX --records "$@" --md > "$r/$name.md" 2> /dev/null
  if grep -q "explored within bounds" "$r/$name.md"; then echo "records: $name: a stale record was printed as explored" >&2; exit 1; fi
}
stale stale-source "$r/root" "$r/rec"
# another leanto version, and a hand-edited source list
mkdir -p "$r/ver" "$r/edited"
sed 's/"leanto": "[^"]*"/"leanto": "0.0.0"/' "$r/rec/counter.json" > "$r/ver/counter.json"
sed 's/fnv1a64:[0-9a-f]*:/fnv1a64:0000000000000000:/' "$r/rec/counter.json" > "$r/edited/counter.json"
stale stale-version .. "$r/ver"
stale stale-edited .. "$r/edited"
# a directory: other JSON is skipped, but a record cut short (an interrupted
# write) or one that does not decode is reported, never passed over
mkdir -p "$r/mixed"
cp "$r/rec/counter.json" "$r/mixed/counter.json"
head -c 200 "$r/rec/counter.json" > "$r/mixed/cut.json"
sed 's/"states": [0-9]*/"states": "many"/' "$r/rec/counter.json" > "$r/mixed/undecodable.json"
echo '{"name": "not a record"}' > "$r/mixed/other.json"
if rec --check "$r/mixed" > "$r/mixed.txt" 2>&1; then echo "records: --check passed on a directory with a cut-short record" >&2; exit 1; fi
grep -q 'cut.json: not JSON' "$r/mixed.txt" || { echo "records: a cut-short record was not reported:" >&2; cat "$r/mixed.txt" >&2; exit 1; }
grep -q 'undecodable.json: a leanto explore record that does not decode' "$r/mixed.txt" \
  || { echo "records: an undecodable record was not reported:" >&2; cat "$r/mixed.txt" >&2; exit 1; }
if grep -q 'other.json' "$r/mixed.txt"; then echo "records: other JSON in a directory was reported" >&2; exit 1; fi
grep -q '^1 record(s) current, 2 not$' "$r/mixed.txt" || { echo "records: mixed directory:" >&2; cat "$r/mixed.txt" >&2; exit 1; }
# --record leaves no temporary file beside the record
if ls "$r/rec" | grep -q tmp; then echo "records: --record left a temporary file" >&2; exit 1; fi
for f in explore-counter explore-runaway explore-paxos; do  # the path and the hash vary with the scratch dir and the sources
  sed "s|$r|REC|g; s/hash [0-9a-f]*/hash HASH/" "$r/$f.txt" > "$r/$f.tmp"; mv "$r/$f.tmp" "$r/$f.txt"
done
for f in stale-source stale-version stale-edited; do
  # the report names the file and the cause, with the record's own path removed (scratch paths differ per run)
  # (and the running version, which changes at every release: "this is leanto X.Y.Z")
  sed "s|$r|REC|g; s/this is leanto [0-9][0-9.]*/this is leanto VERSION/" "$r/$f.txt" > "$r/$f.tmp"; mv "$r/$f.tmp" "$r/$f.txt"
  rm -f "$r/$f-contract.txt" "$r/$f-gen.txt"
done
rm -rf "$r/root" "$r/ver" "$r/edited" "$r/mixed" "$r/mixed.txt" "$r/gen-ts" "$r/gen-plain" "$r/without.json" "$r/rec" "$r/rec-paxos" "$r/unrecorded.json" "$r"/stale-*.md
echo "explored records: only current ones count"
