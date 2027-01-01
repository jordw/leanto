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
  dev lake build Proofs tests.fixtures.small.Ops tests.fixtures.small.Paxos tests.fixtures.small.Cart tests.fixtures.small.Reject tests.fixtures.small.Axioms tests.fixtures.small.Show > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
bash -c "cd $out && tsc -p ."
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
node tests/fixtures/small/ts/ops.test.mts $out/ops.json
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
node tests/fixtures/small/ts/samples.test.mts $out/samples.json
# At once: what leanto reads is what TypeScript reads (functions made at random, these files' functions, and rt.ts), and
# the model that the proofs are about gives what TypeScript gives
typescript="$(npm root -g)/typescript"
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="$(dev lake env printenv LEAN_PATH)"
lean() { local to=$1 file=$2; shift 2; dev env LEAN_BACKTRACE=0 LEAN_PATH="$leanpath" lean --run "../tests/fixtures/small/$file.lean" "$@" > "$out/$to" 2> "$out/$to.err" || { cat "$out/$to.err"; head -c 2000 "$out/$to"; return 1; }
  # (a model with something wrong in it, which ModelTS tries, can ask for an element that isn't there)
  grep -v '^PANIC at List.get!Internal' "$out/$to.err" >&2 || true; }
reads() { node tests/fixtures/small/ts/read.test.mts "$typescript" "$out/$1" "$2"; }
{ lean random.jsonl ReadTS random 3000 && reads random.jsonl 3000; } & a=$!
{ lean files.jsonl ReadTS files of $(ls "$PWD"/$out/*.ts | grep -v /rt.ts) && reads files.jsonl 300; } & b=$!
{ lean rt.jsonl ReadTS files of "$PWD/$out/rt.ts" && reads rt.jsonl 50; } & c=$!
{ mkdir -p $out/model && cp $out/rt.ts $out/package.json $out/model/ && lean model/model.mts ModelTS && node $out/model/model.mts; } & d=$!
{ lean random-rt.jsonl ReadTS random-rt 1000 && reads random-rt.jsonl 950; } & e=$!
failed=0; for p in $a $b $c $d $e; do wait $p || failed=1; done; exit $failed
