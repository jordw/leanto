# Lane java: javac -Xlint:all -Werror over the generated code, over
# Fixtures.JavaTypeVars (generated on its own) and the tests; the JUnit 5
# tests; two libraries generated with different --package prefixes on one
# classpath (tests/java/packages).
. tests/lanes/lib.sh
step "javac -Xlint:all -Werror"
jc() { javac --release 21 -Xlint:all -Werror -encoding UTF-8 "$@"; }
rm -rf "$S/jout" "$S/jtvout"
jc -d "$S/jout" $(find tests/java/gen -name "*.java" | sort)
jc -d "$S/jtvout" $(find "$S/gen/javatv" -name "*.java" | sort)
jc -cp "$S/jout:$JUNIT_JAR" -d "$S/jout" tests/java/*.java
step "junit"
java -jar /opt/junit/junit-platform-console-standalone.jar execute --class-path "$S/jout" \
  --scan-class-path --fail-if-no-tests --disable-banner --disable-ansi-colors --details=summary
step "java: two libraries with --package prefixes on one classpath (tests/java/packages/run.sh)"
sh tests/java/packages/run.sh "$S"
