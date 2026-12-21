#!/bin/bash
# Models item 6: `leanto api <schema.json>` prints each operation's inputs,
# output, guarantees (doc comments from Lean) and targets, as plain text.
#   bash tests/models/api.sh <scratch>   (from tests/lanes/checks.sh, in /work)
set -euo pipefail
base="${1:?usage: bash tests/models/api.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/models-api"; rm -rf "$d"; mkdir -p "$d"
norm() { grep -v '^⚠\|^warning:\|^Hint:\|^Note:\|^\[apply\]\|^$\|declared here' "$1" > "$1.clean" || true; }
(cd /work/dev && lake build -q tests.fixtures.small.Fixtures.Models.B.Specs tests.fixtures.small.Fixtures.Models.B.Proofs)
step "gen A (all six languages, with proofs) and print its api"
for l in ts py rb go java rs; do
  leanto gen tests.fixtures.small.Fixtures.Models.B.Api --to $l --out "$d/$l" > "$d/b-$l.log" 2>&1 ||
    { cat "$d/b-$l.log"; exit 1; }
done
leanto gen tests.fixtures.small.Fixtures.Models.A.Api \
  --to ts --out "$d/ts" --to py --out "$d/py" --to rb --out "$d/rb" \
  --to go --out "$d/go" --to java --out "$d/java" --to rs --out "$d/rs" \
  --proofs tests.fixtures.small.Fixtures.Models.B.Specs tests.fixtures.small.Fixtures.Models.B.Proofs \
  --emit-schema "$d/a.json" > "$d/a.log" 2>&1 || { cat "$d/a.log"; exit 1; }
leanto api "$d/a.json" > "$d/api.txt" 2>&1 || { cat "$d/api.txt"; exit 1; }
norm "$d/api.txt"
python - "$d/api.txt.clean" <<'PY'
import pathlib, sys
text = pathlib.Path(sys.argv[1]).read_text()
src = pathlib.Path("/work/tests/fixtures/small/Fixtures/Models/B/Specs.lean").read_text()
def doc_of(marker):
    i = src.index(marker)
    start = src.rindex("/--", 0, i)
    end = src.index("-/", start)
    return " ".join(x.strip() for x in src[start + 3:end].splitlines()).strip()
fails = []
def check(cond, msg):
    if not cond: fails.append(msg)
check("Model: tests.fixtures.small.Fixtures.Models.A" in text, "model line missing")
check("Targets: ts, py, rb, go, java, rs" in text, "targets line missing")
check("Small.Fixtures.Models.A.score" in text, "score missing")
check("inputs: d: Small.Fixtures.Models.B.Decision" in text, "score inputs missing")
check("output: Nat" in text, "score output missing")
check(doc_of("def score_ge") in text, "proved guarantee doc (from Lean) missing")
check("(proved)" in text, "proved status missing")
check(doc_of("def score_le") in text, "tested-only guarantee doc (from Lean) missing")
check("tested only:" in text, "tested only section missing")
check("Small.Fixtures.Models.A.bumped" in text, "bumped missing")
check("guarantees: none" in text, "bumped should say guarantees: none")
if fails:
    print("models-api FAIL:", file=sys.stderr)
    for f in fails: print(" -", f, file=sys.stderr)
    print(text, file=sys.stderr)
    sys.exit(1)
print("models-api: ok")
PY
step "api of a schema without proofs says guarantees: none, and bad usage exits 2"
leanto gen tests.fixtures.small.Fixtures.Models.B.Api --to ts --out "$d/b" --emit-schema "$d/b.json" > "$d/b.log" 2>&1 || { cat "$d/b.log"; exit 1; }
leanto api "$d/b.json" > "$d/api-b.txt" 2>&1 || { cat "$d/api-b.txt"; exit 1; }
norm "$d/api-b.txt"
grep -q "guarantees: none" "$d/api-b.txt.clean" || { echo "FAIL: B api should say guarantees: none"; cat "$d/api-b.txt.clean"; exit 1; }
if leanto api > /dev/null 2>&1; then echo "FAIL: api without a file exited 0"; exit 1; fi
if leanto api "$d/nope.json" > /dev/null 2>&1; then echo "FAIL: api of a missing file exited 0"; exit 1; fi
echo "models-api: ok (all)"
