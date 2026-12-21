#!/bin/bash
# `leanto review`: the English of tests/fixtures/review/Cases.lean's adversarial
# statements, in every format, against the golden files (the English is
# what the renderer wrote, read and approved by a person; bin/test --update
# rewrites it, and the diff is reviewed), plus properties that must hold of
# any English: statements that differ in Lean read differently, the rendering
# status matches what the English says, the proof status is the existing
# machinery's, and rendering covers exactly the specs `leanto check` lists.
#   bash tests/review/run.sh <scratch>   (from tests/lanes/checks.sh, in /work)
set -euo pipefail
base="${1:?usage: bash tests/review/run.sh <scratch>}"
. tests/lanes/lib.sh
d="$base/review"; rm -rf "$d"; mkdir -p "$d/out"
dev_build tests.fixtures.review.Cases
M=tests.fixtures.review.Cases
step "leanto review: text, text with the Lean, markdown and json of the adversarial cases"
leanto --root .. review $M > "$d/out/cases.txt"
leanto --root .. review $M --lean > "$d/out/cases-lean.txt"
leanto --root .. review $M --format markdown > "$d/out/cases.md"
leanto --root .. review $M --format json > "$d/out/cases.json"
G=tests.fixtures.review.Grammar
step "leanto review: grammar (curried implications, grouped binders, one sentence or layout)"
dev_build $G
leanto --root .. review $G > "$d/out/grammar.txt"
leanto --root .. review $G --format json > "$d/out/grammar.json"
V=tests.fixtures.review.Vocab
step "leanto review: terminology (@[leanto_vocab]) marked apart from the renderer's own words"
dev_build $V
leanto --root .. review $V > "$d/out/vocab.txt"
leanto --root .. review $V --format json > "$d/out/vocab.json"
check "$d/out" tests/review/golden
step "leanto review: the grammar simplifications keep different statements different (tests/review/check.py --grammar)"
python tests/review/check.py "$d/out/grammar.json" --grammar
step "leanto review: terminology is marked, and only what the annotations say (tests/review/check.py --vocab)"
python tests/review/check.py "$d/out/vocab.json" --vocab tests/fixtures/review/Vocab.lean
step "@[leanto_vocab]: every malformed annotation is refused, at a location (tests/review/Reject.lean)"
(cd dev && lake env lean ../tests/review/Reject.lean 2>&1 | grep '^\.\./tests' > "$d/reject.txt") || true
if ! diff -u tests/review/golden-reject.txt "$d/reject.txt"; then
  if $update; then cp "$d/reject.txt" tests/review/golden-reject.txt; else snapshots_differ="$snapshots_differ tests/review/golden-reject.txt"; fi
fi
step "leanto review: the English's own properties (tests/review/check.py)"
python tests/review/check.py "$d/out/cases.json"
step "leanto review: a usage error is exit 2; a statement it cannot read never fails it"
set +e
leanto --root .. review $M --format html > /dev/null 2>&1; [ $? -eq 2 ] || { echo "bad --format: expected exit 2" >&2; exit 1; }
leanto --root .. review $M --nope > /dev/null 2>&1; [ $? -eq 2 ] || { echo "unknown option: expected exit 2" >&2; exit 1; }
leanto --root .. review > /dev/null 2>&1; [ $? -eq 2 ] || { echo "no module: expected exit 2" >&2; exit 1; }
set -e
step "leanto review covers exactly the specs leanto check lists (Specs, proposals, Proofs)"
leanto --root .. review Specs proposals Proofs --format json > "$d/real.json"
leanto --root .. check Specs proposals Proofs > "$d/check.txt" || true
python tests/review/check.py "$d/real.json" --against "$d/check.txt"
end_snapshots
