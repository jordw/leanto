#!/usr/bin/env bash
# Proofs, then the generated Java compiled without warnings and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/java/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/java-new; rm -rf $out/cls
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -rf $out/gen; mkdir -p $out/gen
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/ShowJava.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Backend.Java.JavaOps tests.fixtures.small.ShowJava > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
mkdir -p $out/leanto; cp Leanto/Backend/Java/Rt.java $out/leanto/
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
bash -c "cd $out && javac --release 21 -Xlint:all -Werror -d cls leanto/*.java gen/*.java && javac --release 21 -cp cls -d cls ../../tests/fixtures/small/java/Json.java ../../tests/fixtures/small/java/Check.java && java -cp cls Check ."
