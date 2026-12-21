#!/usr/bin/env bash
# Cross-model output keeps what is data: A's `label` returns a Lean string
# that spells B's names ("Decision of ", " (DecisionCore, total)"); pointing
# A's file at B's must leave it as Lean has it, in every language. A's Ruby
# signatures name B's types by B's path. And a cross-model call to a
# non-public declaration is refused whatever its name looks like.
# Usage: text-check.sh <gen dir> <prefix> (fixtures.sh: "$out/gen" models_)
set -euo pipefail
gen="$1"; pre="$2"
root="$(cd "$(dirname "$0")/../../../../.." && pwd)"
fail() { echo "models text: $*"; exit 1; }
for f in "$gen/${pre}ts/tests/fixtures/small/Fixtures/Models/A/Api.ts" "$gen/${pre}py/tests/fixtures/small/fixtures/models/a/api.py" \
         "$gen/${pre}rb/tests/fixtures/small/fixtures/models/a/api.rb" "$gen/${pre}go/tests/fixtures/small/fixtures/models/a/api/api.go" \
         "$gen/${pre}java/tests/fixtures/small/fixtures/models/a/Api.java" "$gen/${pre}rs/src/tests/fixtures/small/fixtures/models/a/api.rs"; do
  [ -f "$f" ] || fail "no $f"
  grep -q '"Decision of "' "$f" || fail "$f: the string \"Decision of \" was rewritten"
  grep -q '" (DecisionCore, total)"' "$f" || fail "$f: the string \" (DecisionCore, total)\" was rewritten"
done
rbs="$gen/${pre}rb/sig/tests/fixtures/small/fixtures/models/a/api.rbs"
grep -q 'def self.score: (::Tests::Fixtures::Small::Fixtures::Models::B::Api::Decision)' "$rbs" || fail "$rbs: score's parameter is not B's Decision"
grep -q 'A::Api::Decision\|A::Api::::' "$rbs" && fail "$rbs: a type of B is named under A's namespace"
(cd "$root/dev" && lake build -q tests.fixtures.small.Fixtures.Models.C.Install) || exit 1
log="$(mktemp)"
if (cd "$root/dev" && ../bin/slot lake exe leanto --root .. gen tests.fixtures.small.Fixtures.Models.C.Install --to ts --out "$(mktemp -d)" > "$log" 2>&1); then
  fail "gen accepted a cross-model call to B's non-public installFee"
fi
grep -q "calls Small.Fixtures.Models.B.installFee, which is not part of tests.fixtures.small.Fixtures.Models.B's public API" "$log" || { cat "$log"; fail "no refusal for installFee"; }
echo "models text: strings kept in six languages, RBS names B's types, installFee refused"
