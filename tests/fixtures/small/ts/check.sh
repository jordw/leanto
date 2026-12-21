#!/usr/bin/env bash
# Proofs, then the generated TypeScript: type-checked, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/ts/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/ts-new; mkdir -p $out
cp Leanto/Backend/TypeScript/rt.ts $out/; echo '{"type":"module"}' > $out/package.json
sed 's#"include".*#"include": ["*.ts"]#' tests/fixtures/small/config/tsconfig.json > $out/tsconfig.json
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/Show.{trace,olean}  # so that it writes its files again
  dev lake build Proofs tests.fixtures.small.Ops tests.fixtures.small.Paxos tests.fixtures.small.Cart tests.fixtures.small.Reject tests.fixtures.small.Axioms tests.fixtures.small.JsonTest tests.fixtures.small.Show > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
bash -c "cd $out && tsc -p ."
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
node tests/fixtures/small/ts/ops.test.mts $out/ops.json
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
node tests/fixtures/small/ts/samples.test.mts $out/samples.json
# what leanto reads its TypeScript as is what TypeScript reads: of these files' functions, and of functions made at random
typescript="$(npm root -g)/typescript"
dev lake env lean --run ../tests/fixtures/small/ReadTS.lean random 3000 > $out/random.jsonl || { head -c 2000 $out/random.jsonl; exit 1; }
node tests/fixtures/small/ts/read.test.mts "$typescript" $out/random.jsonl 3000
dev lake env lean --run ../tests/fixtures/small/ReadTS.lean files $(ls "$PWD"/$out/*.ts | grep -v /rt.ts) > $out/files.jsonl || { head -c 2000 $out/files.jsonl; exit 1; }
node tests/fixtures/small/ts/read.test.mts "$typescript" $out/files.jsonl 300
