# Lane java: javac -Xlint:all -Werror over the generated code (tests/java/gen,
# and the API JSON tree tests/java/apigen beside it), over
# Fixtures.JavaTypeVars (generated on its own) and the tests; Error Prone's
# default checks over the generated trees; the JUnit 5
# tests (among them tests/java/ApiCodecTest.java, the API JSON codecs against
# Lean's vectors); two libraries generated with different --package prefixes on
# one classpath (tests/java/packages).
. tests/lanes/lib.sh
step "javac -Xlint:all -Werror"
jc() { javac --release 21 -Xlint:all -Werror -encoding UTF-8 "$@"; }
rm -rf "$S/jout" "$S/jtvout"
# the trees the build lane generates (without them find/javac fail less
# clearly: a missing javatv tree once surfaced here as `find: ...: No such file or directory`)
need_dir tests/java/gen "the build lane's gen_core job: gen Fixtures --to java (tests/lanes/gen.sh)"
need_dir tests/java/apigen "the build lane's gen_core job: gen Fixtures.ApiJson --to java --json api --package apigen (tests/lanes/gen.sh)"
need_dir "$S/gen/javatv" "the build lane's job: gen Fixtures.JavaTypeVars --to java --out $S/gen/javatv (tests/lanes/build.sh)"
jc -d "$S/jout" $(find tests/java/gen tests/java/apigen -name "*.java" | sort)
jc -d "$S/jtvout" $(find "$S/gen/javatv" -name "*.java" | sort)
jc -cp "$S/jout:$JUNIT_JAR" -d "$S/jout" tests/java/*.java
step "Error Prone (default checks, -Werror) over the generated code"
# a javac plugin: javac's internals opened to it (errorprone.info/docs/installation)
ep() {
  javac $(for p in api file main model parser processing tree util code comp; do
      printf -- '-J--add-exports=jdk.compiler/com.sun.tools.javac.%s=ALL-UNNAMED ' "$p"; done) \
    -J--add-opens=jdk.compiler/com.sun.tools.javac.code=ALL-UNNAMED \
    -J--add-opens=jdk.compiler/com.sun.tools.javac.comp=ALL-UNNAMED \
    -XDcompilePolicy=simple --should-stop=ifError=FLOW -XDaddTypeAnnotationsToSymbol=true \
    -processorpath "$ERRORPRONE_PATH" -Xplugin:ErrorProne \
    --release 21 -Xlint:all -Werror -encoding UTF-8 "$@"
}
rm -rf "$S/jep" "$S/jtvep"
ep -d "$S/jep" $(find tests/java/gen tests/java/apigen -name "*.java" | sort)
ep -d "$S/jtvep" $(find "$S/gen/javatv" -name "*.java" | sort)
step "junit"
java -jar /opt/junit/junit-platform-console-standalone.jar execute --class-path "$S/jout" \
  --scan-class-path --fail-if-no-tests --disable-banner --disable-ansi-colors --details=summary
step "java: two libraries with --package prefixes on one classpath (tests/java/packages/run.sh)"
sh tests/java/packages/run.sh "$S"
