#!/bin/bash
# --require-spec=all (Leanto/Contract.lean, `lacking`; docs/guide.md): every spec
# that mentions a function must be proved, and one tested-only spec fails it.
#   bash tests/contract/spec-gate.sh <ct>      (from tests/lanes/build.sh, in /work)
# Fixtures.SpecGateAll (all proved) passes at every strength; Fixtures.SpecGateTested
# passes `--require-spec` (one proved spec is enough) and fails `=all`, naming the
# tested-only spec. A refused gen writes nothing.
set -euo pipefail
ct="${1:?usage: bash tests/contract/spec-gate.sh <ct>}"
. tests/lanes/lib.sh
d="$ct/spec-gate"; rm -rf "$d"; mkdir -p "$d"
g() { leanto --root .. gen "$@"; }

# all proved: every gate passes
for gate in "" "--require-spec" "--require-spec=one" "--require-spec=any" "--require-spec=all"; do
  g Fixtures.SpecGateAll --to ts --out "$d/all-ok$gate" --proofs Fixtures.SpecGateAll $gate > /dev/null \
    || { echo "spec-gate: all-proved Fixtures.SpecGateAll fails '$gate'" >&2; exit 1; }
done
echo "ok: all-proved passes every --require-spec"

# one tested-only spec: the default (and =any) pass, =all fails and names it
g Fixtures.SpecGateTested --to ts --out "$d/tested-one" --proofs Fixtures.SpecGateTested --require-spec > /dev/null \
  || { echo "spec-gate: --require-spec fails a function with a proved spec" >&2; exit 1; }
g Fixtures.SpecGateTested --to ts --out "$d/tested-any" --proofs Fixtures.SpecGateTested --require-spec=any > /dev/null \
  || { echo "spec-gate: --require-spec=any fails a tested-only spec" >&2; exit 1; }
if g Fixtures.SpecGateTested --to ts --out "$d/tested-all" --proofs Fixtures.SpecGateTested --require-spec=all > /dev/null 2> "$d/tested-all.err"; then
  echo "spec-gate: --require-spec=all accepted a tested-only spec" >&2; exit 1
fi
grep -qF "error: --require-spec=all: 1 public function(s) not meeting it" "$d/tested-all.err" \
  || { echo "spec-gate: the =all error has no header:" >&2; cat "$d/tested-all.err" >&2; exit 1; }
grep -qE "^  Fixtures\.SpecGateTested\.clamp \(.*\): proved\$" "$d/tested-all.err" \
  || { echo "spec-gate: the =all error does not name clamp with its status" >&2; cat "$d/tested-all.err" >&2; exit 1; }
grep -qE "^    Fixtures\.SpecGateTested\.Spec\.clampKeeps \(Fixtures/SpecGateTested\.lean:[0-9]+\): tested only\$" "$d/tested-all.err" \
  || { echo "spec-gate: the =all error does not name clampKeeps (tested only) with its file" >&2; cat "$d/tested-all.err" >&2; exit 1; }
if grep -qF "clampAtLeastTen" "$d/tested-all.err"; then
  echo "spec-gate: the =all error names a spec that is proved" >&2; exit 1; fi
[ ! -e "$d/tested-all" ] || { echo "spec-gate: a refused gen wrote $d/tested-all" >&2; exit 1; }
echo "ok: a tested-only spec passes one and any, and =all names it"
