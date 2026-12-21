#!/bin/bash
# Models item 5: `leanto schema diff` over schemas generated from fixture
# variants (tests/fixtures/small/Fixtures/Models/E/{Old,New,Added}.lean), plus mutations of
# a generated schema for changes Lean cannot vary alone (a generated name,
# a passing convention, a parameter list).
#   bash tests/models/diff.sh <scratch>   (from tests/lanes/checks.sh, in /work)
set -euo pipefail
base="${1:?usage: bash tests/models/diff.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/models-diff"; rm -rf "$d"; mkdir -p "$d"
norm() { grep -E '^(incompatible|compatible):' "$1" > "$1.clean" || true; }
(cd /work/dev && lake build -q tests.fixtures.small.Fixtures.Models.E.Old tests.fixtures.small.Fixtures.Models.E.New tests.fixtures.small.Fixtures.Models.E.Added tests.fixtures.small.Fixtures.Models.B.Api tests.fixtures.small.Fixtures.Models.B.Proofs)
for v in Old New Added; do
  leanto gen tests.fixtures.small.Fixtures.Models.E.$v --to ts --out "$d/$v" --emit-schema "$d/$v.json" > "$d/$v.log" 2>&1 ||
    { cat "$d/$v.log"; exit 1; }
done
leanto gen tests.fixtures.small.Fixtures.Models.B.Api --to ts --out "$d/b" --emit-schema "$d/b.json" --proofs tests.fixtures.small.Fixtures.Models.B.Specs tests.fixtures.small.Fixtures.Models.B.Proofs > "$d/b.log" 2>&1 ||
  { cat "$d/b.log"; exit 1; }
step "old -> new: incompatible (removed op/field, changed parameter type), exit 1, incompatible first"
if leanto schema diff "$d/Old.json" "$d/New.json" > "$d/diff-new.txt" 2>&1; then
  echo "FAIL: schema diff old->new exited 0"; exit 1
fi
norm "$d/diff-new.txt"
grep -q "incompatible: removed operation Small.Fixtures.Models.E.gone" "$d/diff-new.txt.clean" || { cat "$d/diff-new.txt.clean"; exit 1; }
grep -q "incompatible: removed field Small.Fixtures.Models.E.Thing.label" "$d/diff-new.txt.clean" || { cat "$d/diff-new.txt.clean"; exit 1; }
grep -q "incompatible: operation Small.Fixtures.Models.E.op parameter n changed type from Nat to String" "$d/diff-new.txt.clean" || { cat "$d/diff-new.txt.clean"; exit 1; }
[ "$(head -n1 "$d/diff-new.txt.clean")" = "$(grep -m1 incompatible "$d/diff-new.txt.clean")" ] || { echo "FAIL: incompatible changes are not first"; cat "$d/diff-new.txt.clean"; exit 1; }
grep -q "incompatible: added field Small.Fixtures.Models.E.Thing.title" "$d/diff-new.txt.clean" || { cat "$d/diff-new.txt.clean"; exit 1; }
step "old -> added: only additions, exit 0"
leanto schema diff "$d/Old.json" "$d/Added.json" > "$d/diff-added.txt" 2>&1 || { cat "$d/diff-added.txt"; exit 1; }
norm "$d/diff-added.txt"
grep -q "compatible: added operation Small.Fixtures.Models.E.extra" "$d/diff-added.txt.clean" || { cat "$d/diff-added.txt.clean"; exit 1; }
if grep -q incompatible "$d/diff-added.txt.clean"; then echo "FAIL: additions-only diff has incompatible lines"; cat "$d/diff-added.txt.clean"; exit 1; fi
step "old -> old: no changes, exit 0"
leanto schema diff "$d/Old.json" "$d/Old.json" > "$d/diff-same.txt" 2>&1 || { cat "$d/diff-same.txt"; exit 1; }
norm "$d/diff-same.txt"
[ ! -s "$d/diff-same.txt.clean" ] || { echo "FAIL: identical schemas diffed non-empty"; cat "$d/diff-same.txt.clean"; exit 1; }
step "mutations of a generated schema: generated name, passing convention, parameter list"
python - "$d" <<'PY'
import json, pathlib, sys
d = pathlib.Path(sys.argv[1])
b = json.loads((d / "b.json").read_text())
renamed = json.loads(json.dumps(b))
renamed["functions"][0]["names"]["ts"] = "renamedTotal"
(d / "b-renamed.json").write_text(json.dumps(renamed))
passed = json.loads(json.dumps(b))
passed["functions"][0]["params"][0]["pass"]["ts"] = "ref"
(d / "b-pass.json").write_text(json.dumps(passed))
weaker = json.loads(json.dumps(b))
op = next(f for f in weaker["functions"] if f["guarantees"])
op["testedOnly"] = op["testedOnly"] + op["guarantees"][:1]
op["guarantees"] = op["guarantees"][1:]
(d / "b-weaker.json").write_text(json.dumps(weaker))
fewer = json.loads(json.dumps(b))
fewer["targets"] = []
(d / "b-fewer.json").write_text(json.dumps(fewer))
shorter = json.loads(json.dumps(b))
shorter["functions"][0]["params"] = []
(d / "b-shorter.json").write_text(json.dumps(shorter))
PY
if leanto schema diff "$d/b.json" "$d/b-renamed.json" > "$d/diff-renamed.txt" 2>&1; then echo "FAIL: generated-name change exited 0"; exit 1; fi
norm "$d/diff-renamed.txt"
grep -q "generated name of operation" "$d/diff-renamed.txt.clean" || { cat "$d/diff-renamed.txt.clean"; exit 1; }
if leanto schema diff "$d/b.json" "$d/b-pass.json" > "$d/diff-pass.txt" 2>&1; then echo "FAIL: passing-convention change exited 0"; exit 1; fi
norm "$d/diff-pass.txt"
grep -q "passing convention" "$d/diff-pass.txt.clean" || { cat "$d/diff-pass.txt.clean"; exit 1; }
if leanto schema diff "$d/b.json" "$d/b-shorter.json" > "$d/diff-shorter.txt" 2>&1; then echo "FAIL: parameter-list change exited 0"; exit 1; fi
norm "$d/diff-shorter.txt"
grep -q "changed its parameter list" "$d/diff-shorter.txt.clean" || { cat "$d/diff-shorter.txt.clean"; exit 1; }
step "mutations: a guarantee no longer proved, a removed target"
if leanto schema diff "$d/b.json" "$d/b-weaker.json" > "$d/diff-weaker.txt" 2>&1; then echo "FAIL: a guarantee lost its proof and diff exited 0"; exit 1; fi
norm "$d/diff-weaker.txt"
grep -q "is no longer proved (tested only)" "$d/diff-weaker.txt.clean" || { cat "$d/diff-weaker.txt.clean"; exit 1; }
if leanto schema diff "$d/b.json" "$d/b-fewer.json" > "$d/diff-fewer.txt" 2>&1; then echo "FAIL: a removed target exited 0"; exit 1; fi
norm "$d/diff-fewer.txt"
grep -q "incompatible: removed target ts" "$d/diff-fewer.txt.clean" || { cat "$d/diff-fewer.txt.clean"; exit 1; }
echo "models-diff: ok"
