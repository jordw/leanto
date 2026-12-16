#!/usr/bin/env bash
# `leanto gen --validate` (proofs-0.8 M2, Leanto/Validate.lean): the doc comment of each
# exported function says whether its translation is proved, in every language, and a
# wrong transcription is not proved. Checks:
#   1. Fixtures.Validate (fixtures/tests in Fixtures/Validate.lean): in each language's
#      generated code, five functions' translations are proved and one (a USize signature,
#      which the printer refuses) is tested only; of the five, those proved end to end
#      (Leanto/EndToEnd.lean) say so instead: five in TypeScript, Rust, Go, Java and Ruby,
#      none in the languages with no backend proof; none is under the transcription
#      hypothesis (`total`, a lambda, was until Leanto/Denote.lean covered lambda-taking
#      primitives); without --validate, no label is written;
#   1b. --require-proved refuses, naming each function not proved end to end and its first
#      failing link, and writes nothing; in Python it refuses all six (no backend proof);
#   2. tests/validate/Mutant.lean: for each form of M2 (Fixtures/ValidateForms.lean,
#      Fixtures/ValidateMore.lean, Fixtures/ValidateNormal.lean, Fixtures/ValidateLoop.lean, and gap), the printed
#      transcription is proved, and with one piece of its text replaced it is tested only
#      (the case count is fixed at 23, so a dropped case is noticed);
#   3. tests/validate/Denote.lean: the kernel check that a printed transcription is
#      its plain IR's denotation (link 1 with no hypothesis, docs/end-to-end.md)
#      accepts the right IR and rejects a wrong one.
# Run from the repository root, after the dev package is built (the build lane).
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD"
work="$(mktemp -d -t leanto-validate.XXXXXX)"
trap 'rm -rf "$work"' EXIT
status=0

# the fixtures the mutants load are built here (`lake env lean` does not build them)
(cd dev && lake build Fixtures.Validate Fixtures.ValidateForms Fixtures.ValidateMore Fixtures.ValidateNormal Fixtures.ValidateLoop Fixtures.Deep > /dev/null)

proved='leanto: translation proved (pre-pass IR = source, mechanically checked)'
tested='leanto: translation tested only ('
e2e='leanto: proved end to end ('
# every link holds, but link 1 only under the transcription hypothesis: f_ir
# was not shown to be its IR's denotation (no function of Fixtures.Validate)
hyp='leanto: proved end to end under the transcription hypothesis ('
for lang in ts rb py java go rs; do
  out="$work/$lang"
  (cd dev && lake exe leanto gen Fixtures.Validate --to "$lang" --out "$out" --validate > /dev/null 2> "$out.err")
  p="$( (grep -rF "$proved" "$out" || true) | wc -l)"
  t="$( (grep -rF "$tested" "$out" || true) | wc -l)"
  e="$( (grep -rF "$e2e" "$out" || true) | wc -l)"
  h="$( (grep -rF "$hyp" "$out" || true) | wc -l)"
  case "$lang" in ts|rs|go|java|rb) want_e=5; want_h=0;; *) want_e=0; want_h=0;; esac
  if [ "$((p + e + h))" != 5 ] || [ "$t" != 1 ] || [ "$e" != "$want_e" ] || [ "$h" != "$want_h" ]; then
    echo "$lang: --validate labelled $e proved end to end, $h under the transcription hypothesis, $p translation proved and $t tested only; Fixtures/Validate.lean has 5 proved ($want_e end to end, $want_h under the hypothesis) and 1 refused" >&2
    status=1
  fi
  if [ "$e" != 0 ]; then
    label="leanto: proved end to end ($(case "$lang" in ts) echo TS;; go) echo Go;; java) echo Java;; rb) echo Ruby;; *) echo Rust;; esac))"
    if [ "$( (grep -rF "$label" "$out" || true) | wc -l)" != "$e" ]; then
      echo "$lang: the end-to-end label is not \"$label\"" >&2
      status=1
    fi
  fi
  # the summary line every gen prints
  if ! grep -q "^leanto: $((6 - want_e)) of 6 exported functions not proved end to end (" "$out.err"; then
    echo "$lang: no summary line for $((6 - want_e)) of 6 not proved end to end:" >&2
    cat "$out.err" >&2
    status=1
  fi
  # --require-proved: refuses, one located error per function not proved end to end
  if (cd dev && lake exe leanto gen Fixtures.Validate --to "$lang" --out "$out.req" --require-proved > /dev/null 2> "$out.req.err"); then
    echo "$lang: --require-proved accepted Fixtures.Validate, which has functions not proved end to end" >&2
    status=1
  fi
  n="$(grep -c 'Validate.lean:[0-9]*:[0-9]*: error: --require-proved: ' "$out.req.err" || true)"
  if [ "$n" != "$((6 - want_e))" ] || [ -e "$out.req" ]; then
    echo "$lang: --require-proved: $n located errors (expected $((6 - want_e))), or it wrote files:" >&2
    cat "$out.req.err" >&2
    status=1
  fi
  if [ "$lang" = py ] && [ "$(grep -c 'backend: no proof of the Python backend yet' "$out.req.err" || true)" != 6 ]; then
    echo "py: --require-proved does not give the missing backend proof as the reason for all six" >&2
    status=1
  fi
  if grep -rF "$tested" "$out" | grep -qv "(not transcribed: "; then
    echo "$lang: the tested-only label of Fixtures.Validate is not the printer's refusal" >&2
    status=1
  fi
  (cd dev && lake exe leanto gen Fixtures.Validate --to "$lang" --out "$out.plain" > /dev/null 2> "$out.plain.err")
  if grep -rq 'leanto: translation' "$out.plain" || grep -rq 'leanto: proved end to end' "$out.plain"; then
    echo "$lang: a label is written without --validate" >&2
    status=1
  fi
done

mutant="$work/mutant.txt"
: > "$mutant"
for mod in Fixtures.Validate Fixtures.ValidateForms Fixtures.ValidateMore Fixtures.ValidateNormal Fixtures.ValidateLoop; do
  # a run that dies (an out-of-memory kill is exit 137, with no message) is
  # reported with its exit code, not only as missing lines
  rc=0
  (cd dev && lake env lean --run "$root/tests/validate/Mutant.lean" "$mod") >> "$mutant" 2> "$work/mutant.err" || rc=$?
  if [ "$rc" != 0 ]; then
    echo "tests/validate/Mutant.lean $mod: exited with code $rc$([ "$rc" = 137 ] && echo ' (killed: SIGKILL, often out of memory)')" >&2
    cat "$work/mutant.err" >&2
    status=1
  fi
done
check() { # $1: what is counted, $2: the count, $3: the expected count
  if [ "$2" != "$3" ]; then
    echo "tests/validate/Mutant.lean: $1: $2, expected $3" >&2
    cat "$mutant" >&2
    status=1
  fi
}
n="$(grep -c '^mutant ' "$mutant" || true)"
check "cases" "$n" 23
check "cases made (their text replaced)" "$(grep -c '^mutant .*: made$' "$mutant" || true)" "$n"
check "right transcriptions proved" "$(grep -c '^right .*: translation proved (' "$mutant" || true)" "$n"
check "wrong transcriptions tested only, not proved" \
  "$(grep -c '^wrong .*: translation tested only (no proof of the transcription by the automation)$' "$mutant" || true)" "$n"

if ! (cd dev && lake env lean "$root/tests/validate/Denote.lean") > "$work/denote.txt" 2>&1; then
  echo "tests/validate/Denote.lean: the kernel's denotation check accepted a wrong IR or rejected the right one:" >&2
  cat "$work/denote.txt" >&2
  status=1
fi

# the hypothesis label and its refusal, on a fixture of its own
bash tests/validate/hypothesis.sh || status=1

if [ "$status" = 0 ]; then
  echo "tests/validate: labels in six languages (5 proved, 1 tested only; 5 end to end in TypeScript, in Rust, in Java, in Go and in Ruby; none without --validate); --require-proved refuses; $n wrong transcriptions are tested only; a wrong IR is not a transcription's denotation"
fi
exit "$status"
