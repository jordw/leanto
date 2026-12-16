#!/usr/bin/env bash
# The label "proved end to end under the transcription hypothesis" and its
# --require-proved refusal, in each language with a backend proof, on
# Fixtures/ValidateHyp.lean: two functions every link holds for except link 1
# with no hypothesis, each outside the denotation for a lasting reason
# (`pick`: a type parameter; `twiceLocal`: a function-typed local, which
# TypeScript's checker does not cover either: link 3 there).
# Run from the repository root, in the dev environment (tests/validate/run.sh calls it).
set -euo pipefail
cd "$(dirname "$0")/../.."
work="$(mktemp -d -t leanto-validate-hyp.XXXXXX)"
trap 'rm -rf "$work"' EXIT
status=0
(cd dev && lake build Fixtures.ValidateHyp > /dev/null)

hyp='leanto: proved end to end under the transcription hypothesis ('
for lang in ts rs go java; do
  out="$work/$lang"
  case "$lang" in
    ts) L=TypeScript; want="pick"; target="twiceLocal";;
    rs) L=Rust; want="pick twiceLocal"; target="";;
    go) L=Go; want="pick twiceLocal"; target="";;
    java) L=Java; want="pick twiceLocal"; target="";;
  esac
  nwant="$(echo $want | wc -w)"
  (cd dev && lake exe leanto gen Fixtures.ValidateHyp --to "$lang" --out "$out" --validate > /dev/null 2> "$out.err")
  h="$( (grep -rF "$hyp" "$out" || true) | wc -l)"
  if [ "$h" != "$nwant" ]; then
    echo "$lang: $h functions labelled under the transcription hypothesis, expected $nwant ($want)" >&2
    status=1
  fi
  if grep -rqF 'leanto: proved end to end (' "$out"; then
    echo "$lang: a function of Fixtures/ValidateHyp.lean is labelled proved end to end with no hypothesis" >&2
    status=1
  fi
  # --require-proved refuses each, located, with the reason
  if (cd dev && lake exe leanto gen Fixtures.ValidateHyp --to "$lang" --out "$out.req" --require-proved > /dev/null 2> "$out.req.err"); then
    echo "$lang: --require-proved accepted Fixtures.ValidateHyp" >&2
    status=1
  fi
  for f in $want; do
    if ! grep -qE "^Fixtures/ValidateHyp.lean:[0-9]+:[0-9]+: error: --require-proved: Fixtures.ValidateHyp.$f is not proved end to end \($L\): hypothesis: f_ir is not shown to be its IR's denotation" "$out.req.err"; then
      echo "$lang: --require-proved does not refuse $f for the transcription hypothesis:" >&2
      cat "$out.req.err" >&2
      status=1
    fi
  done
  for f in $target; do
    if ! grep -qE "^Fixtures/ValidateHyp.lean:[0-9]+:[0-9]+: error: --require-proved: Fixtures.ValidateHyp.$f is not proved end to end \($L\): target: " "$out.req.err"; then
      echo "$lang: --require-proved does not refuse $f at link 3:" >&2
      cat "$out.req.err" >&2
      status=1
    fi
  done
  if [ -e "$out.req" ] && [ -n "$(ls -A "$out.req")" ]; then
    echo "$lang: --require-proved wrote files" >&2
    status=1
  fi
done
if [ "$status" = 0 ]; then
  echo "tests/validate/hypothesis.sh: under the transcription hypothesis, labelled and refused by --require-proved, in TypeScript (pick), Rust, Go and Java (pick, twiceLocal)"
fi
exit "$status"
