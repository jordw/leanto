#!/usr/bin/env bash
# Proofs, then the generated TypeScript: type-checked, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/ts/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/ts-new; mkdir -p $out
echo '{"type":"module"}' > $out/package.json
sed 's#"include".*#"include": ["*.ts"]#' tests/fixtures/small/config/tsconfig.json > $out/tsconfig.json
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/Show.{trace,olean}  # so that it writes its files again
  dev lake build Proofs tests.fixtures.small.Ops tests.fixtures.small.Paxos tests.fixtures.small.Cart tests.fixtures.small.Reject tests.fixtures.small.Axioms tests.fixtures.small.Show > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
bash -c "cd $out && tsc -p ."
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
node tests/fixtures/small/ts/ops.test.mts $out/ops.json
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
node tests/fixtures/small/ts/samples.test.mts $out/samples.json
# The model that the proofs are about gives what TypeScript gives. (That the text is the tree: tests/printer/ts.sh.)
mkdir -p $out/model; cp $out/rt.ts $out/package.json $out/model/
dev env LEAN_BACKTRACE=0 lake env lean --run ../tests/fixtures/small/ModelTS.lean > $out/model/model.mts 2> $out/model/err || { cat $out/model/err; head -c 2000 $out/model/model.mts; exit 1; }
# (a model with something wrong in it, which ModelTS tries, can ask for an element that isn't there)
grep -v '^PANIC at List.get!Internal' $out/model/err >&2 || true
node $out/model/model.mts
