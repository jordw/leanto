#!/bin/bash
# Models item 4: the schema names the model, its dependencies, per-operation
# guarantees (from --proofs, with doc comments; tested-only separately) and
# targets. Docs are checked against the doc comments in the Lean fixture.
#   bash tests/models/schema.sh <scratch>   (from tests/lanes/checks.sh, in /work)
set -euo pipefail
base="${1:?usage: bash tests/models/schema.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/models-schema"; rm -rf "$d"; mkdir -p "$d"
(cd /work/dev && lake build -q tests.fixtures.small.Fixtures.Models.B.Specs tests.fixtures.small.Fixtures.Models.B.Proofs)
proofs="--proofs tests.fixtures.small.Fixtures.Models.B.Specs tests.fixtures.small.Fixtures.Models.B.Proofs"
step "gen B beside A, then A with --proofs and --emit-schema"
leanto gen tests.fixtures.small.Fixtures.Models.B.Api --to ts --out "$d/a" > "$d/ba.log" 2>&1 ||
  { cat "$d/ba.log"; exit 1; }
leanto gen tests.fixtures.small.Fixtures.Models.A.Api --to ts --out "$d/a" $proofs --emit-schema "$d/a.json" > "$d/a.log" 2>&1 ||
  { cat "$d/a.log"; exit 1; }
step "gen B with --proofs and --emit-schema"
leanto gen tests.fixtures.small.Fixtures.Models.B.Api --to ts --out "$d/b" $proofs --emit-schema "$d/b.json" > "$d/b.log" 2>&1 ||
  { cat "$d/b.log"; exit 1; }
step "a gen-cache hit still writes the guarantees"
leanto gen tests.fixtures.small.Fixtures.Models.B.Api --to ts --out "$d/a2" > "$d/ba2.log" 2>&1 ||
  { cat "$d/ba2.log"; exit 1; }
leanto gen tests.fixtures.small.Fixtures.Models.A.Api --to ts --out "$d/a2" $proofs --emit-schema "$d/a2.json" > "$d/a2.log" 2>&1 ||
  { cat "$d/a2.log"; exit 1; }
python - "$d" <<'PY'
import json, pathlib, sys
d = pathlib.Path(sys.argv[1])
a = json.loads((d / "a.json").read_text())
a2 = json.loads((d / "a2.json").read_text())
b = json.loads((d / "b.json").read_text())
specs_src = pathlib.Path("/work/tests/fixtures/small/Fixtures/Models/B/Specs.lean").read_text()
def doc_of(marker):
    i = specs_src.index(marker)
    start = specs_src.rindex("/--", 0, i)
    end = specs_src.index("-/", start)
    text = specs_src[start + 3:end]
    return " ".join(x.strip() for x in text.splitlines()).strip()
fails = []
def check(cond, msg):
    if not cond: fails.append(msg)
check(a["model"] == "tests.fixtures.small.Fixtures.Models.A", f"A model is {a.get('model')!r}")
check(b["model"] == "tests.fixtures.small.Fixtures.Models.B", f"B model is {b.get('model')!r}")
check(a["targets"] == ["ts"], f"A targets {a.get('targets')!r}")
check(b["dependencies"] == [], f"B dependencies {b.get('dependencies')!r}")
check(len(a["dependencies"]) == 1 and a["dependencies"][0]["model"] == "tests.fixtures.small.Fixtures.Models.B",
      f"A dependencies {a.get('dependencies')!r}")
ops = a["dependencies"][0]["operations"] if a["dependencies"] else []
check(ops == ["Small.Fixtures.Models.B.total", "Small.Fixtures.Models.B.bump"], f"A dep ops {ops!r}")
fns = {f["lean"]: f for f in a["functions"]}
score = fns["Small.Fixtures.Models.A.score"]
check(len(score["guarantees"]) == 1, f"score guarantees {score.get('guarantees')!r}")
if score["guarantees"]:
    g = score["guarantees"][0]
    check(g["name"] == "Small.Fixtures.Models.B.Spec.score_ge", f"guarantee name {g!r}")
    check(g["doc"] == doc_of("def score_ge"), f"guarantee doc {g!r} vs Lean docstring")
    check(g["status"] == "proved", f"guarantee status {g!r}")
check(len(score["testedOnly"]) == 1, f"score testedOnly {score.get('testedOnly')!r}")
if score["testedOnly"]:
    g = score["testedOnly"][0]
    check(g["name"] == "Small.Fixtures.Models.B.Spec.score_le", f"testedOnly name {g!r}")
    check(g["doc"] == doc_of("def score_le"), f"testedOnly doc {g!r} vs Lean docstring")
check(fns["Small.Fixtures.Models.A.bumped"]["guarantees"] == [], "bumped guarantees not empty")
bfns = {f["lean"]: f for f in b["functions"]}
tot = bfns["Small.Fixtures.Models.B.total"]
check(any(g["name"].endswith("total_ge") and g["doc"] == doc_of("def total_ge") for g in tot["guarantees"]),
      f"B total guarantees {tot.get('guarantees')!r}")
check(a2 == a, "cache-hit schema differs (guarantees lost?)")
if fails:
    print("models-schema FAIL:", file=sys.stderr)
    for f in fails: print(" -", f, file=sys.stderr)
    sys.exit(1)
print("models-schema: ok (model, dependencies, guarantees with Lean doc comments, targets)")
PY
