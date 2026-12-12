#!/bin/bash
# Where a public function stands in a spec, and what a kit hypothesis bounds,
# through `let`, an applied lambda, `if`, and helpers the contract cannot
# unfold (Fixtures/ContractPositions.lean, which documents each case):
#   bash tests/contract/positions.sh <ct>      (from tests/lanes/build.sh, in /work)
# Fails if a function a spec only assumes reads "proved", or if a kit that
# assumes more than its Faults.spec is listed with Faults.spec's exclusions.
set -euo pipefail
ct="${1:?usage: bash tests/contract/positions.sh <ct>}"
. tests/lanes/lib.sh
d="$ct/positions"; rm -rf "$d"; mkdir -p "$d"
FX=Fixtures.ContractPositions
leanto --root .. contract $FX --proofs $FX > "$d/contract.json"
python -I - "$d/contract.json" <<'PY'
import json, sys
want = {
    # function: (function status, spec position, kits listed, unresolved?)
    "control": ("proved", "result", [], False),
    "letFn": ("none", "assumes", [], False),
    "betaFn": ("none", "assumes", [], False),
    "outFn": ("none", "assumes", [], False),
    "iteFn": ("none", "assumes", [], False),
    "kitStrict": ("proved under assumptions", "result", [], True),
    "kitQuiet": ("proved under assumptions", "result", [], True),
    "kitLet": ("proved under assumptions", "result", [], True),
    "kitFalse": ("proved under assumptions", "result", [], True),
    "kitOut": ("none", "assumes", [], True),
}
got = {}
for f in json.load(open(sys.argv[1]))["functions"]:
    mod, short = f["function"].rsplit(".", 1)
    if mod != "Fixtures.ContractPositions":
        continue
    [s] = f["specs"]
    got[short] = (f["status"], s["position"], [k["kit"] for k in s.get("assumptions", [])],
                  bool(s.get("unresolved")))
bad = [f"{k}: expected {v}, got {got.get(k)}" for k, v in want.items() if got.get(k) != v]
if bad:
    sys.exit("positions: " + "; ".join(bad))
PY
