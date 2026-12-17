#!/usr/bin/env bash
# Proofs, then the generated TypeScript: type-checked, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=.lake/ts-new; mkdir -p $out
cp Leanto/Small/ts/rt.ts $out/; echo '{"type":"module"}' > $out/package.json
sed 's#"include".*#"include": ["*.ts"]#' tests/ts/tsconfig.json > $out/tsconfig.json
rm -f dev/.lake/build/lib/lean/Small/Show.{trace,olean}  # so that it writes its files again
bin/dev --dev lake build Proofs Small.Ops Small.Paxos Small.Cart Small.Reject Small.Axioms Small.JsonTest Small.Show > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
bin/dev bash -c "cd $out && tsc -p ."
bin/dev --dev lake env lean --run ../Small/Vectors.lean > $out/ops.json || { head -c 2000 $out/ops.json; exit 1; }
node Small/ts/ops.test.mts $out/ops.json
bin/dev --dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json || { head -c 2000 $out/samples.json; exit 1; }
node Small/ts/samples.test.mts $out/samples.json
