#!/usr/bin/env bash
# Proofs, then the generated Java compiled without warnings and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash Small/java/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/java-new; rm -rf $out/cls
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -rf $out/gen; mkdir -p $out/gen
  rm -f dev/.lake/build/lib/lean/Small/ShowJava.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Small.JavaOps Small.ShowJava > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
mkdir -p $out/leanto; cp Leanto/Small/java/Rt.java $out/leanto/
# the functions that divide are the ones that Leanto/Runtime/Java.lean transcribes
"$(command -v python3 || command -v python)" - <<'PY'
import re
new, old = open("Leanto/Small/java/Rt.java").read(), open("runtime/java/leanto/rt/Rt.java").read()
for f in ["natSub", "natDiv", "natMod", "intDiv", "intMod"]:
    part = re.search(r"  public static BigInteger %s\(.*?\n  }\n" % f, new, re.S)
    assert part and part[0] in old, f + " is not the one in runtime/java"
PY
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../Small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
bash -c "cd $out && javac --release 21 -Xlint:all -Werror -d cls leanto/*.java gen/*.java && javac --release 21 -cp cls -d cls ../../Small/java/Json.java ../../Small/java/Check.java && java -cp cls Check ."
