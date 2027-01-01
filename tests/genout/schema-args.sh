#!/bin/bash
# The schema says what a type of the user's is applied to, and `schema diff` sees a change of it; an older schema,
# which didn't say it, isn't a change.
#   bash tests/genout/schema-args.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/schema-args"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.UnusedParameter
dev_build $M
leanto gen $M --to ts --out "$d/ts" --emit-schema "$d/new.json" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
python - "$d" <<'PY'
import json, sys
d = sys.argv[1]
s = json.load(open(f"{d}/new.json"))
f = next(f for f in s["functions"] if f["lean"].endswith(".bags"))
ns = "Fixtures.UnusedParameter."
assert f["returns"] == {"ref": ns + "Id", "args": [{"ref": ns + "Bag"}]}, f["returns"]
assert f["params"][1]["type"] == {"ref": ns + "Id", "args": [{"list": "nat"}]}, f["params"][1]
f["returns"]["args"] = [{"ref": ns + "Pt"}]
json.dump(s, open(f"{d}/other.json", "w"))
def without(x):
    if isinstance(x, dict): return {k: without(v) for k, v in x.items() if not ("ref" in x and k == "args")}
    return [without(v) for v in x] if isinstance(x, list) else x
json.dump(without(s), open(f"{d}/old.json", "w"))
PY
! leanto schema diff "$d/new.json" "$d/other.json" > "$d/diff.txt" || { echo "FAIL: a change of a type's argument is none"; exit 1; }
grep -q "bags changed its result type from Fixtures.UnusedParameter.Id Fixtures.UnusedParameter.Bag to Fixtures.UnusedParameter.Id Fixtures.UnusedParameter.Pt" "$d/diff.txt" || { cat "$d/diff.txt"; exit 1; }
for p in "old new" "new old"; do set -- $p; leanto schema diff "$d/$1.json" "$d/$2.json" > "$d/diff.txt" && [ ! -s "$d/diff.txt" ] || { echo "FAIL: $p"; cat "$d/diff.txt"; exit 1; }; done
leanto api "$d/new.json" | grep -q "j: Fixtures.UnusedParameter.Id (List Nat)" || { echo "FAIL: api"; exit 1; }
# and how many parameters a type has in each language: an option of one takes another in TypeScript
M=tests.fixtures.small.Fixtures.Models.Held.Api
dev_build $M
leanto gen $M --to ts --out "$d/held/ts" --to go --out "$d/held/go" --emit-schema "$d/held.json" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
python - "$d" <<'PY'
import json, sys
d = sys.argv[1]
s = json.load(open(f"{d}/held.json"))
t = next(t for t in s["types"] if t["lean"].endswith(".Span"))
assert len(t["params"]["ts"]) == 2 and len(t["params"]["go"]) == 1, t["params"]
t["params"]["ts"].pop()
json.dump(s, open(f"{d}/one.json", "w"))
for t in s["types"]: t.pop("params")
json.dump(s, open(f"{d}/none.json", "w"))
PY
! leanto schema diff "$d/one.json" "$d/held.json" > "$d/diff.txt" && grep -q "Span has other type parameters in ts" "$d/diff.txt" || { echo "FAIL: another type parameter is no change"; cat "$d/diff.txt"; exit 1; }
leanto schema diff "$d/none.json" "$d/held.json" > "$d/diff.txt" && [ ! -s "$d/diff.txt" ] || { echo "FAIL: an older schema"; cat "$d/diff.txt"; exit 1; }
echo "genout schema args: passed"
