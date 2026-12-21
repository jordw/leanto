#!/usr/bin/env bash
# The compiler's own checks, from the host, one language after another:
#   tests/fixtures/small/check.sh [ts|go|rb|py|java|rust|fixtures ...]
# bin/test runs the same as lanes, in parallel, after one build.
set -uo pipefail
cd "$(dirname "$0")/../../.."
bad=0
for l in ${@:-ts go rb py java rust fixtures}; do
  if [ $l = fixtures ]; then s=tests/fixtures/small/fixtures.sh; else s=tests/fixtures/small/$l/check.sh; fi
  if bin/dev bash $s > .lake/small-$l.log 2>&1; then echo "ok    $l"
  else echo "FAIL  $l (.lake/small-$l.log)"; tail -5 .lake/small-$l.log; bad=1; fi
done
exit $bad
