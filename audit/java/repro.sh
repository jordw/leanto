#!/bin/sh
# Every repro of audit/java/REPORT.md, in order. From the repository root:
#   bin/dev sh audit/java/repro.sh            (inside the dev image: Lean, JDK 25)
# Generated code goes to audit/java/out/ (ignored by git). Lean computes every
# expected value: compare.sh diffs a probe's #eval output against the Java
# harness's, line by line; the fuzz and benchmark exes are compiled Lean.
set -u
cd "$(dirname "$0")"
here="$(pwd)"
sec() { printf '\n######## %s\n' "$1"; }
compile_errors() { sh run.sh "$1" 2>&1 | grep -E "error:|^[0-9]+ errors?" | head -"${2:-12}"; }
runh() {  # module harness [program args]; JFLAGS: flags for java
  m="$1"; h="$2"; shift 2
  sh run.sh "$m" >/dev/null 2>&1
  cls="out/$m.classes"
  javac --release 25 -encoding UTF-8 -cp "$cls" -d "$cls" harness/Show.java "harness/$h.java" && java ${JFLAGS:-} -cp "$cls" "$h" "$@"
}

sec "W1 hand-written BEq/Hashable map keys (Probe/Keys.lean)"
sh compare.sh Probe.Keys ProbeKeys
sec "W1b the same keys in a signature or ofList are rejected (Probe/KeysSig.lean)"
(cd probe && lake build Probe.KeysSig 2>&1 | grep '^error: Probe' | cut -c1-160)

sec "N1 constructor records shadowing JDK/runtime types (Probe/Names.lean)"
compile_errors Probe.Names 6
sec "N1 the known case: Response.payment vs Payment (Probe/Shadow.lean)"
compile_errors Probe.Shadow
sec "N2-N4 other collisions (Probe/Names2.lean, Probe/String.lean)"
compile_errors Probe.Names2 30
compile_errors Probe.String
sec "N5 a field named CODEC (Probe/KeywordsCodec.lean); every other keyword is escaped (Probe/Keywords.lean)"
compile_errors Probe.KeywordsCodec 2
sh compare.sh Probe.Keywords ProbeKeywords

sec "F1 a function value applied to fewer arguments (Probe/FnsPartial.lean)"
compile_errors Probe.FnsPartial 3
sh compare.sh Probe.Fns ProbeFns

sec "H1-H5 host boundary (Probe/Host.lean, harness/ProbeHost.java)"
runh Probe.Host ProbeHost

sec "J1-J7 hostile JSON (harness/ProbeJson.java over Probe.Host's codecs)"
cls=out/Probe.Host.classes
javac --release 25 -encoding UTF-8 -cp "$cls" -d "$cls" harness/ProbeJson.java && java -cp "$cls" ProbeJson

sec "D1 recursion depth, default stack and -Xss512k (Probe/Deep.lean)"
(cd probe && lake build Probe.Deep 2>&1 | grep '^info:')
runh Probe.Deep ProbeDeep | grep -v " = "
JFLAGS=-Xss512k runh Probe.Deep ProbeDeep | grep -v " = "

sec "K1 two generated libraries on one classpath"
sh run.sh Probe.Fuzz >/dev/null 2>&1
rm -rf out/libA out/libB && mkdir -p out/libA out/libB
javac --release 25 -encoding UTF-8 -d out/libA $(find out/Probe.Host -name "*.java")
javac --release 25 -encoding UTF-8 -d out/libB $(find out/Probe.Fuzz -name "*.java")
javac --release 25 -cp out/libA:out/libB -d out/libA harness/ProbeTwoLibs.java
java -cp out/libA:out/libB ProbeTwoLibs 2>&1 | head -2
java -cp out/libB:out/libA ProbeTwoLibs 2>&1 | head -2
sec "K2 modules differing only in case (Probe/CaseRoot.lean)"
# Probe/Cases/util.lean is written here, not committed: next to Util.lean it
# would collide in a checkout on a case-insensitive file system (macOS)
printf 'import Leanto\nnamespace Probe.Cases.util\n@[leanto] def lower (n : Nat) : Nat := n + 2\nend Probe.Cases.util\n' > probe/Probe/Cases/util.lean
compile_errors Probe.CaseRoot 4
find out/Probe.CaseRoot/probe -name "*.java"

sec "V1 Java 21 / 17 (tests/java/gen)"
for r in 21 17; do
  rm -rf out/v$r && mkdir -p out/v$r
  echo "--release $r:"; javac --release $r -encoding UTF-8 -d out/v$r $(find ../../tests/java/gen -name "*.java" | sort) 2>&1 | grep "error:" | sed "s/.*error: //" | sort | uniq -c
done

sec "P1/P2 benchmarks: compiled Lean, then generated Java"
(cd probe && lake build bench >/dev/null 2>&1 && .lake/build/bin/bench 1000000 | tail -5)
runh Probe.Bench ProbeBench 1000000

sec "OK differential fuzz (Probe/Fuzz.lean): 4 x 3000 seeds"
(cd probe && lake build fuzz >/dev/null 2>&1 && .lake/build/bin/fuzz 3000 > ../out/fuzz-lean.txt)
sh run.sh Probe.Fuzz >/dev/null 2>&1
cls=out/Probe.Fuzz.classes
javac --release 25 -encoding UTF-8 -cp "$cls" -d "$cls" harness/ProbeFuzz.java && java -cp "$cls" ProbeFuzz 3000 > out/fuzz-java.txt
if cmp -s out/fuzz-lean.txt out/fuzz-java.txt; then echo "fuzz: $(wc -l < out/fuzz-lean.txt) lines agree"; else diff out/fuzz-lean.txt out/fuzz-java.txt | head; fi
sec "OK panics, Except, nested Option (Probe/Panics.lean)"
sh compare.sh Probe.Panics ProbePanics
diff out/Probe.Panics.lean.err out/Probe.Panics.java.err && echo "panic messages agree"
