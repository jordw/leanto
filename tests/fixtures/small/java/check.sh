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
  dev lake build Proofs Leanto.Backend.Java.JavaText tests.fixtures.small.ShowJava > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
mkdir -p $out/leanto; cp Leanto/Backend/Java/Rt.java $out/leanto/
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
# At once: the generated code, that the model that the proofs are about gives what Java gives (methods made at random, and Rt.java's), and that
# leanto reads Java as javac's own parser does
bash -c "cd $out && javac --release 21 -Xlint:all -Werror -d cls leanto/*.java gen/*.java && javac --release 21 -cp cls -d cls ../../tests/fixtures/small/java/Json.java ../../tests/fixtures/small/java/Check.java && java -cp cls Check ." & a=$!
{ m=.lake/java-model; rm -rf $m; mkdir -p $m/leanto && cp Leanto/Backend/Java/Rt.java $m/leanto/ &&
  dev lake env lean --run ../tests/fixtures/small/RandomJava.lean "$PWD/$m" && (cd $m && javac -nowarn -d cls leanto/Rt.java gen/M.java Main.java && java -cp cls Main); } & b=$!
{ r=.lake/java-read; mkdir -p $r/cls && read() { dev lake env lean --run ../tests/fixtures/small/ReadJava.lean "$@"; } &&
  { read random 12000 > $r/random.txt & read files 300 "$PWD"/$out/gen/*.java > $r/files.txt && wait $!; } &&
  inside=$(for p in tree code util; do echo "--add-exports jdk.compiler/com.sun.tools.javac.$p=ALL-UNNAMED"; done) &&
  javac $inside -d $r/cls tests/fixtures/small/java/Read.java && java $inside -cp $r/cls Read $r/random.txt 1000 && java $inside -cp $r/cls Read $r/files.txt 400; } & c=$!
{ t=.lake/java-rt; rm -rf $t; mkdir -p $t/leanto && cp Leanto/Backend/Java/Rt.java $t/leanto/ &&
  dev lake env lean --run ../tests/fixtures/small/RandomRtJava.lean "$PWD/$t" && (cd $t && javac -nowarn -d cls leanto/Rt.java Main.java && java -cp cls Main); } & d=$!
# What Error Prone finds by default: nothing in Rt.java; and in the generated code no error, but for what the code compares with itself
# because the Lean does (`'0' ≤ '0'`), and warnings of style.
{ e=.lake/java-errorprone; rm -rf $e; mkdir -p $e &&
  inside=$(for p in api code comp file main model parser processing tree util; do echo "-J--add-exports=jdk.compiler/com.sun.tools.javac.$p=ALL-UNNAMED"; done; for p in code comp; do echo "-J--add-opens=jdk.compiler/com.sun.tools.javac.$p=ALL-UNNAMED"; done) &&
  check() { to=$1; how=$2; shift 2; javac $inside --release 21 -XDcompilePolicy=simple --should-stop=ifError=FLOW -processorpath "$ERRORPRONE_PATH" "-Xplugin:ErrorProne $how" -d "$to" "$@" > "$to.log" 2>&1 || { cat "$to.log"; false; }; } &&
  check $e/rt "" -Werror Leanto/Backend/Java/Rt.java && check $e/gen "-XepAllErrorsAsWarnings:false -Xep:IdentityBinaryExpression:OFF" $out/leanto/Rt.java $out/gen/*.java; } & f=$!
failed=0; for p in $a $b $c $d $f; do wait $p || failed=1; done
[ $failed = 0 ]
