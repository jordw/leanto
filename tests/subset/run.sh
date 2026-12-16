#!/usr/bin/env bash
# The provable subset (docs/provable-subset.md, Leanto/Subset.lean). Checks:
#   1. Fixtures/SubsetIn.lean (one function per In row of the page): every
#      function is in (`leanto list --subset`), and gen translates the module
#      in all six languages: an In row that gen refuses is a bug in the page;
#   2. Fixtures/SubsetOut.lean (one function per Out row, a callee that takes
#      its caller out, a generic private helper): every function is out, with
#      the reason and location in tests/subset/SubsetOut.txt (rewrite it with
#      `bash tests/subset/run.sh --update` and review the diff);
#   3. Fixtures.Validate: gen --validate prints the split line after its
#      summary, and --require-proved says outside the subset or in it, keeping
#      the failing link (the labels themselves: tests/validate/run.sh).
# Run from the repository root in the dev container: bin/dev bash tests/subset/run.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
work="$(mktemp -d -t leanto-subset.XXXXXX)"
trap 'rm -rf "$work"' EXIT
status=0
(cd dev && lake build Fixtures.SubsetIn Fixtures.SubsetOut Fixtures.Validate > /dev/null)
leanto() { (cd dev && lake exe leanto "$@"); }

# 1. In
leanto list --subset Fixtures.SubsetIn > "$work/in.txt"
if grep -q ' out: ' "$work/in.txt" || ! grep -Eq '^([0-9]+) of \1 exported functions in the provable subset;' "$work/in.txt"; then
  echo "Fixtures.SubsetIn: a function is not in the provable subset:" >&2
  grep -v ' in$' "$work/in.txt" >&2
  status=1
fi
for lang in ts rb py java go rs; do
  if ! leanto gen Fixtures.SubsetIn --to "$lang" --out "$work/gen-$lang" > /dev/null 2> "$work/gen-$lang.err"; then
    echo "Fixtures.SubsetIn: gen --to $lang refuses an In row of docs/provable-subset.md:" >&2
    cat "$work/gen-$lang.err" >&2
    status=1
  fi
done

# 2. Out
leanto list --subset Fixtures.SubsetOut > "$work/out.txt"
if grep -q ' in$' "$work/out.txt"; then
  echo "Fixtures.SubsetOut: a function is in the provable subset:" >&2
  grep ' in$' "$work/out.txt" >&2
  status=1
fi
if [ "${1:-}" = --update ]; then
  cp "$work/out.txt" tests/subset/SubsetOut.txt
elif ! diff -u tests/subset/SubsetOut.txt "$work/out.txt" >&2; then
  echo "Fixtures.SubsetOut: the reasons differ from tests/subset/SubsetOut.txt (above)" >&2
  status=1
fi

# 3. gen --validate and --require-proved on Fixtures.Validate (bumpUSize is out)
leanto gen Fixtures.Validate --to ts --out "$work/v" --validate > /dev/null 2> "$work/v.err"
if ! grep -q '^leanto: of the 1 not proved end to end (TypeScript): 1 outside the provable subset (1 USize/ISize), 0 in the subset, not proved yet' "$work/v.err"; then
  echo "gen --validate: no split line for Fixtures.Validate:" >&2
  cat "$work/v.err" >&2
  status=1
fi
# Fixtures.ValidateHyp: `pick` is out (a type parameter), `twiceLocal` is in and not proved yet
if leanto gen Fixtures.ValidateHyp --to py --out "$work/r" --require-proved > /dev/null 2> "$work/r.err"; then
  echo "--require-proved accepted Fixtures.ValidateHyp in Python" >&2
  status=1
fi
if [ "$(grep -c 'error: --require-proved: ' "$work/r.err" || true)" != 2 ] ||
   ! grep -q 'twiceLocal is not proved end to end (Python): hypothesis: .*; in the subset, not proved yet$' "$work/r.err" ||
   ! grep -q 'pick is not proved end to end (Python): hypothesis: .*; outside the provable subset: Fixtures/ValidateHyp.lean:[0-9]*:[0-9]*: type parameter' "$work/r.err"; then
  echo "--require-proved: the errors do not separate the subset's reasons from leanto's gaps:" >&2
  cat "$work/r.err" >&2
  status=1
fi

if [ "$status" = 0 ]; then
  echo "tests/subset: $(grep -c ' in$' "$work/in.txt") declarations of Fixtures.SubsetIn in, generated in six languages; $(grep -c ' out: ' "$work/out.txt") of Fixtures.SubsetOut out with their reasons; gen --validate and --require-proved separate the two"
fi
exit "$status"
