#!/bin/bash
# Vacuous specs (Leanto/Vacuous.lean, docs/guide.md): a proved spec whose
# statement says nothing (`∀ n, f n = f n`, `True`, `P → P`) is a warning in
# `leanto check` and in the contract, never a failure; `--require-spec=all`
# does not count it as proved; a meaningful `f n = g n` is not flagged.
#   bash tests/contract/vacuous.sh <ct>      (from tests/lanes/build.sh, in /work)
set -euo pipefail
ct="${1:?usage: bash tests/contract/vacuous.sh <ct>}"
. tests/lanes/lib.sh
d="$ct/vacuous"; rm -rf "$d"; mkdir -p "$d"
FX=Fixtures.VacuousSpec

# leanto check: the three vacuous specs are warned about, sameValue is not, exit 0
leanto --root .. check $FX > "$d/check.txt" 2>&1 \
  || { echo "vacuous: leanto check fails on a warning (it must not)" >&2; cat "$d/check.txt" >&2; exit 1; }
python -I - "$d/check.txt" <<'PY'
import sys
warned = {}
for line in open(sys.argv[1]):
    if line.lstrip().startswith("warning: "):
        name = line.split("warning: ", 1)[1].split(":", 1)[0]
        warned[name.rsplit(".", 1)[1]] = line
want = {"selfEq", "trueConclusion", "hypOwn"}
if set(warned) != want:
    sys.exit(f"vacuous: check warned about {sorted(warned)}, expected {sorted(want)}")
PY
echo "ok: leanto check warns about exactly the three vacuous specs, and passes"

# the contract: the reason rides on each vacuous spec, and not on sameValue
leanto --root .. contract $FX --proofs $FX > "$d/contract.json" 2> "$d/contract.err"
python -I - "$d/contract.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1]))
specs = {}
for f in d["functions"]:
    for s in f["specs"]:
        specs[s["spec"].rsplit(".", 1)[1]] = s
for name in ("selfEq", "trueConclusion", "hypOwn"):
    s = specs.get(name)
    if s is None or "vacuous" not in s or s["status"] != "proved":
        sys.exit(f"vacuous: {name} has no 'vacuous' reason in the contract JSON: {s}")
s = specs.get("sameValue")
if s is None or "vacuous" in s:
    sys.exit(f"vacuous: sameValue (f n = tripled n) is flagged or missing: {s}")
PY
grep -q "warning: Fixtures.VacuousSpec.Spec.selfEq" "$d/contract.err" \
  || { echo "vacuous: the contract prints no warning for selfEq" >&2; exit 1; }
echo "ok: the contract carries the reason on the three specs only, and warns"

# --require-spec (one) keeps counting a vacuous proved spec: the default is unchanged
leanto --root .. gen $FX --to ts --out "$d/one" --proofs $FX --require-spec > /dev/null 2>&1 \
  || { echo "vacuous: --require-spec (one) fails a function with a proved spec" >&2; exit 1; }
# --require-spec=all does not: f is named with each vacuous spec, and sameValue is not
if leanto --root .. gen $FX --to ts --out "$d/all" --proofs $FX --require-spec=all > /dev/null 2> "$d/all.err"; then
  echo "vacuous: --require-spec=all accepted vacuous specs" >&2; exit 1
fi
for name in selfEq trueConclusion hypOwn; do
  grep -qE "^    Fixtures\.VacuousSpec\.Spec\.$name \(.*\): proved \(vacuous: " "$d/all.err" \
    || { echo "vacuous: =all does not name $name as a vacuous proof:" >&2; cat "$d/all.err" >&2; exit 1; }
done
if sed -n '/^error:/,$p' "$d/all.err" | grep -qF "sameValue"; then
  echo "vacuous: =all names the meaningful sameValue spec" >&2; exit 1; fi
echo "ok: =all does not count a vacuous spec as proved; sameValue passes"

# Specs/, proposals/ and Proofs/: the check runs and passes (warnings are reported, not failed)
leanto --root .. check Specs proposals Proofs > "$d/specs.txt" 2>&1 \
  || { echo "vacuous: leanto check over Specs/ proposals/ Proofs/ fails" >&2; exit 1; }
echo "ok: leanto check over Specs/ proposals/ Proofs/ passes ($(grep -c '^ok' "$d/specs.txt") specs ok, $(grep -c 'warning:' "$d/specs.txt" || true) warnings)"
