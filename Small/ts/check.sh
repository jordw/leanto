#!/usr/bin/env bash
# Proofs, then the generated TypeScript: type-checked, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash Small/ts/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/ts-new; mkdir -p $out
cp Leanto/Backend/TypeScript/rt.ts $out/; echo '{"type":"module"}' > $out/package.json
sed 's#"include".*#"include": ["*.ts"]#' Small/config/tsconfig.json > $out/tsconfig.json
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/Small/Show.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Small.Ops Small.Paxos Small.Cart Small.Reject Small.Axioms Small.JsonTest Small.Show > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
bash -c "cd $out && tsc -p ."
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../Small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
node Small/ts/ops.test.mts $out/ops.json
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
node Small/ts/samples.test.mts $out/samples.json
