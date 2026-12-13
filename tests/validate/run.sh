#!/usr/bin/env bash
# `leanto gen --validate` (proofs-0.8 M2, Leanto/Validate.lean): the doc comment of each
# exported function says whether its translation is proved, in every language, and a
# wrong transcription is not proved. Checks:
#   1. Fixtures.Validate (fixtures/tests in Fixtures/Validate.lean): in each language's
#      generated code, four functions are labelled proved and one (a lambda, which the
#      printer refuses) tested only; without --validate, no label is written;
#   2. tests/validate/Mutant.lean: the printed transcription of `gap` is proved, and
#      with its `-` written as `+` it is tested only.
# Run from the repository root, after the dev package is built (the build lane).
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD"
work="$(mktemp -d -t leanto-validate.XXXXXX)"
trap 'rm -rf "$work"' EXIT
status=0

proved='leanto: translation proved (pre-pass IR = source, mechanically checked)'
tested='leanto: translation tested only ('
for lang in ts rb py java go rs; do
  out="$work/$lang"
  (cd dev && lake exe leanto gen Fixtures.Validate --to "$lang" --out "$out" --validate > /dev/null)
  p="$(grep -rF "$proved" "$out" | wc -l)"
  t="$(grep -rF "$tested" "$out" | wc -l)"
  if [ "$p" != 4 ] || [ "$t" != 1 ]; then
    echo "$lang: --validate labelled $p proved and $t tested only; Fixtures/Validate.lean has 4 proved and 1 refused" >&2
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

(cd dev && lake env lean --run "$root/tests/validate/Mutant.lean") > "$work/mutant.txt"
expect() {
  if ! grep -qxF "$1" "$work/mutant.txt"; then
    echo "tests/validate/Mutant.lean: expected the line: $1" >&2
    cat "$work/mutant.txt" >&2
    status=1
  fi
}
expect "mutant: made"
expect "right Fixtures.Validate.gap $proved"
expect "wrong Fixtures.Validate.gap ${tested}no proof of the transcription by the automation)"

if [ "$status" = 0 ]; then
  echo "tests/validate: labels in six languages (4 proved, 1 tested only; none without --validate); a wrong transcription is tested only"
fi
exit "$status"
