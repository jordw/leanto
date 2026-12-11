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
stale() { # <name> <root> <records...>: --check must fail and say why; the contract must not list it
  local name="$1" root="$2"; shift 2
  if leanto --root "$root" explore --check "$@" > "$r/$name.txt" 2>&1; then echo "records: $name: --check passed" >&2; exit 1; fi
  if leanto --root "$root" contract $FX --proofs $FX --records "$@" --check "$r/with.json" > "$r/$name-contract.txt" 2>&1; then
    echo "records: $name: contract --check passed on a stale record" >&2; exit 1; fi
  if leanto --root "$root" gen $FX --to ts --out "$r/gen-stale" --proofs $FX --records "$@" --check > "$r/$name-gen.txt" 2>&1; then
    echo "records: $name: gen --check passed on a stale record" >&2; exit 1; fi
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
for f in explore-counter explore-runaway explore-paxos; do  # the path and the hash vary with the scratch dir and the sources
  sed "s|$r|REC|g; s/hash [0-9a-f]*/hash HASH/" "$r/$f.txt" > "$r/$f.tmp"; mv "$r/$f.tmp" "$r/$f.txt"
done
for f in stale-source stale-version stale-edited; do
  # the report names the file and the cause, with the record's own path removed (scratch paths differ per run)
  # (and the running version, which changes at every release: "this is leanto X.Y.Z")
  sed "s|$r|REC|g; s/this is leanto [0-9][0-9.]*/this is leanto VERSION/" "$r/$f.txt" > "$r/$f.tmp"; mv "$r/$f.tmp" "$r/$f.txt"
  rm -f "$r/$f-contract.txt" "$r/$f-gen.txt"
done
rm -rf "$r/root" "$r/ver" "$r/edited" "$r/gen-ts" "$r/gen-stale" "$r/rec" "$r/rec-paxos" "$r/unrecorded.json" "$r"/stale-*.md
echo "explored records: only current ones count"
