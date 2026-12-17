#!/usr/bin/env bash
# Proofs, then the generated Java compiled without warnings and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=.lake/java-new; rm -rf $out/cls $out/gen; mkdir -p $out/gen $out/leanto
cp Leanto/Small/java/Rt.java $out/leanto/
rm -f dev/.lake/build/lib/lean/Small/ShowJava.{trace,olean}  # so that it writes its files again
bin/dev --dev lake build Proofs Leanto.Small.JavaOps Small.ShowJava > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
# the functions that divide are the ones that Leanto/Runtime/Java.lean transcribes
python3 - <<'PY'
import re
new, old = open("Leanto/Small/java/Rt.java").read(), open("runtime/java/leanto/rt/Rt.java").read()
for f in ["natSub", "natDiv", "natMod", "intDiv", "intMod"]:
    part = re.search(r"  public static BigInteger %s\(.*?\n  }\n" % f, new, re.S)
    assert part and part[0] in old, f + " is not the one in runtime/java"
PY
bin/dev --dev lake env lean --run ../Small/Vectors.lean > $out/ops.json || { head -c 2000 $out/ops.json; exit 1; }
bin/dev --dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json || { head -c 2000 $out/samples.json; exit 1; }
bin/dev bash -c "cd $out && javac --release 21 -Xlint:all -Werror -d cls leanto/*.java gen/*.java && javac --release 21 -cp cls -d cls ../../tests/java/Json.java ../../Small/java/Check.java && java -cp cls Check ."
