#!/usr/bin/env bash
# `leanto gen --validate` (proofs-0.8 M2, Leanto/Validate.lean): the doc comment of each
# exported function says whether its translation is proved, in every language, and a
# wrong transcription is not proved. Checks:
#   1. Fixtures.Validate (fixtures/tests in Fixtures/Validate.lean): in each language's
#      generated code, five functions are labelled proved and one (a USize signature, which
#      the printer refuses) tested only; without --validate, no label is written;
#   2. tests/validate/Mutant.lean: for each form of M2 (Fixtures/ValidateForms.lean,
#      Fixtures/ValidateMore.lean, and gap), the printed transcription is proved, and with
#      one piece of its text replaced it is tested only (the case count is fixed at 15, so a
#      dropped case is noticed).
# Run from the repository root, after the dev package is built (the build lane).
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD"
work="$(mktemp -d -t leanto-validate.XXXXXX)"
trap 'rm -rf "$work"' EXIT
status=0

# the fixtures the mutants load are built here (`lake env lean` does not build them)
(cd dev && lake build Fixtures.Validate Fixtures.ValidateForms Fixtures.ValidateMore > /dev/null)

proved='leanto: translation proved (pre-pass IR = source, mechanically checked)'
tested='leanto: translation tested only ('
for lang in ts rb py java go rs; do
  out="$work/$lang"
  (cd dev && lake exe leanto gen Fixtures.Validate --to "$lang" --out "$out" --validate > /dev/null)
  p="$(grep -rF "$proved" "$out" | wc -l)"
  t="$(grep -rF "$tested" "$out" | wc -l)"
  if [ "$p" != 5 ] || [ "$t" != 1 ]; then
    echo "$lang: --validate labelled $p proved and $t tested only; Fixtures/Validate.lean has 5 proved and 1 refused" >&2
    status=1
  fi
  if grep -rF "$tested" "$out" | grep -qv "(not transcribed: "; then
    echo "$lang: the tested-only label of Fixtures.Validate is not the printer's refusal" >&2
    status=1
  fi
  (cd dev && lake exe leanto gen Fixtures.Validate --to "$lang" --out "$out.plain" > /dev/null)
  if grep -rq 'leanto: translation' "$out.plain"; then
    echo "$lang: a label is written without --validate" >&2
    status=1
  fi
done

mutant="$work/mutant.txt"
: > "$mutant"
for mod in Fixtures.Validate Fixtures.ValidateForms Fixtures.ValidateMore; do
  (cd dev && lake env lean --run "$root/tests/validate/Mutant.lean" "$mod") >> "$mutant"
done
check() { # $1: what is counted, $2: the count, $3: the expected count
  if [ "$2" != "$3" ]; then
    echo "tests/validate/Mutant.lean: $1: $2, expected $3" >&2
    cat "$mutant" >&2
    status=1
  fi
}
n="$(grep -c '^mutant ' "$mutant" || true)"
check "cases" "$n" 15
check "cases made (their text replaced)" "$(grep -c '^mutant .*: made$' "$mutant" || true)" "$n"
check "right transcriptions proved" "$(grep -c '^right .*: translation proved (' "$mutant" || true)" "$n"
check "wrong transcriptions tested only, not proved" \
  "$(grep -c '^wrong .*: translation tested only (no proof of the transcription by the automation)$' "$mutant" || true)" "$n"

if [ "$status" = 0 ]; then
  echo "tests/validate: labels in six languages (5 proved, 1 tested only; none without --validate); $n wrong transcriptions are tested only"
fi
exit "$status"
