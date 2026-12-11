#!/bin/bash
# Assumption kits in the contract (M3, proposals/rpc-interface.md, Leanto/ContractKits.lean):
#   bash tests/contract/kits.sh <ct>      (from tests/lanes/build.sh, in /work)
# Runs `leanto contract` on Fixtures.ContractKits (and the real Raft kit) and
# writes what it printed to <ct>/kits (compared with tests/contract/kits-snapshots
# by the lane). Also fails if a spec that takes a kit, or that has a hypothesis
# that looks like an environment assumption, is printed as plain "proved", or
# if an ordinary precondition makes a spec "proved under assumptions".
set -euo pipefail
ct="${1:?usage: bash tests/contract/kits.sh <ct>}"
. tests/lanes/lib.sh
k="$ct/kits"; rm -rf "$k"; mkdir -p "$k"
FX=Fixtures.ContractKits
contract() { leanto --root .. contract "$@"; }
contract $FX --proofs $FX > "$k/Fixtures.ContractKits.json"
contract $FX --proofs $FX --md > "$k/Fixtures.ContractKits.md"
leanto --root .. gen $FX --to ts --out "$k/gen-ts" --proofs $FX > /dev/null
# the doc block carries the label, the kit and what it excludes
sed -n '/^\/\*\*/,/\*\//p' "$k/gen-ts/Fixtures/ContractKits.ts" | sed 's/^[ \/*]*//' | grep -E "^(Lean: |proved|tested only|specs: none)" > "$k/block-ts.txt" || true
# the classification, by function, from the JSON (the snapshot holds the rest)
python -I - "$k/Fixtures.ContractKits.json" > "$k/classes.txt" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
for f in d["functions"]:
    short = f["function"].rsplit(".", 1)[1]
    for s in f["specs"]:
        kits = ",".join(k["kit"].rsplit(".", 1)[1] for k in s.get("assumptions", []))
        unres = len(s.get("unresolved", []))
        print(f"{short}\t{s['status']}\tkits={kits or '-'}\tunresolved={unres}")
PY
expect() { # <function> <status> <kits> <unresolved>: the fixture's documented case
  grep -qP "^$1\t$2\tkits=$3\tunresolved=$4\$" "$k/classes.txt" \
    || { echo "kits: $1: expected $2 (kits $3, unresolved $4); got: $(grep -P "^$1\t" "$k/classes.txt" | tr '\n' '|')" >&2; exit 1; }
}
expect plain "proved" - 0
expect precond "proved" - 0          # an ordinary precondition is not an assumption
expect dataFn "proved" - 0           # a hypothesis about a data function is not one either
expect inConclusion "proved" - 0     # Faults.spec only in the conclusion
expect link "proved" - 0             # the documented false negative
expect netOnly "proved under assumptions" NetKit 0
expect both "proved under assumptions" NetKit,StoreKit 0
expect viaHelper "proved under assumptions" NetKit 0
expect testedKit "tested only" NetKit 0
expect fakeKit "proved under assumptions" - 1
expect byAssum "proved under assumptions" - 1
expect byField "proved under assumptions" - 1
expect byBinder "proved under assumptions" - 1
expect byPredicate "proved under assumptions" - 1
# the environment bounded by more than Faults.spec: no exclusions claimed for the kit
expect strictNone "proved under assumptions" - 1
expect strictField "proved under assumptions" - 1
expect strictWith "proved under assumptions" - 1
# the bound passed to a helper: read where the helper puts it
expect viaArg "proved under assumptions" NetKit 0
expect viaArgNone "proved under assumptions" - 1
grep -q 'kit `Fixtures.ContractKits.NetKit` beyond its Faults.spec' "$k/Fixtures.ContractKits.md" \
  || { echo "kits: a kit used beyond its Faults.spec is not named as such" >&2; exit 1; }
# a function with a plain proved spec and a kit spec is proved, and lists both
grep -A3 '^## `Fixtures.ContractKits.mixed`' "$k/Fixtures.ContractKits.md" | head -1 | grep -q ": proved$" \
  || { echo "kits: mixed is not proved" >&2; exit 1; }
# no plain "proved" line names a kit or an unresolved hypothesis
if grep -E '^- proved: .*(kit |unresolved)' "$k/Fixtures.ContractKits.md"; then
  echo "kits: a spec with assumptions was printed as plain proved" >&2; exit 1; fi
grep -q "^proved under assumptions" "$k/block-ts.txt" || { echo "kits: the doc block has no assumption line" >&2; exit 1; }
# --require-spec: proved under assumptions is a proof (decision, proposals/rpc-interface.md)
# the real kit: Raft's election safety under Faults.spec
contract Examples.Raft --proofs Specs.Raft Proofs.Raft Proofs.RaftKit > "$k/raft.json"
python -I - "$k/raft.json" > "$k/raft-kit.txt" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
seen = {}
for f in d["functions"]:
    for s in f["specs"]:
        seen[s["spec"]] = (s["status"], s.get("assumptions", []), s.get("unresolved", []))
for name in sorted(seen):
    st, kits, un = seen[name]
    print(name, st, "unresolved=%d" % len(un))
    for k in kits:
        print("  kit", k["kit"], "excludes", ", ".join(k["excludes"]), "| undetermined:", ", ".join(k["undetermined"]) or "-")
PY
grep -q "kit Examples.RaftKit excludes misdelivery" "$k/raft-kit.txt" || { echo "kits: Raft's kit is not read" >&2; exit 1; }
rm -rf "$k/gen-ts" "$k/raft.json"
echo "assumption kits are classified"
