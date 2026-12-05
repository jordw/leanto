#!/bin/sh
# Error Prone over generated Java (inside the dev image):
#   bin/dev sh audit/java/errorprone.sh <dir with .java files> [extra -Xep flags]
# Needs audit/java/out/tools/error_prone_core-2.53.0-with-dependencies.jar
# (from Maven Central; not committed).
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
src="$1"; shift
ep="$here/out/tools/error_prone_core-2.53.0-with-dependencies.jar"
mkdir -p "$here/out/ep.classes"
javac -J--add-exports=jdk.compiler/com.sun.tools.javac.api=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.file=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.main=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.model=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.parser=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.processing=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.tree=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.util=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.code=ALL-UNNAMED \
  -J--add-exports=jdk.compiler/com.sun.tools.javac.comp=ALL-UNNAMED \
  -J--add-opens=jdk.compiler/com.sun.tools.javac.code=ALL-UNNAMED \
  -J--add-opens=jdk.compiler/com.sun.tools.javac.comp=ALL-UNNAMED \
  -XDcompilePolicy=simple --should-stop=ifError=FLOW \
  -processorpath "$ep:$here/out/tools/dataflow-errorprone-3.41.0-eisop1.jar" \
  -Xmaxwarns 100000 "-Xplugin:ErrorProne $*" \
  -encoding UTF-8 -d "$here/out/ep.classes" $(find "$src" -name "*.java" | sort)
