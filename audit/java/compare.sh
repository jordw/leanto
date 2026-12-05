#!/bin/sh
# Diff Lean's #eval output for a probe module against the Java harness's.
#   bin/dev sh audit/java/compare.sh Probe.Keys ProbeKeys [java flags...]
# Lean: the `info:` lines `lake build` prints for the module's #evals, in order.
# Java: audit/java/harness/<Harness>.java, compiled against the generated code.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
m="$1"; h="$2"; shift 2
sh "$here/run.sh" "$m" >/dev/null
f="$(echo "$m" | tr . /).lean"
cd "$here/probe"
touch "$f"
lake build "$m" 2>&1 | grep '^info: ' | sed 's/^info: [^:]*:[0-9]*:[0-9]*: //' > "$here/out/$m.lean.all"
# panic messages (Lean prints them on stderr when compiled) are compared separately
grep -v '^PANIC at \|^Error: ' "$here/out/$m.lean.all" > "$here/out/$m.lean.txt" || true
grep '^PANIC at \|^Error: ' "$here/out/$m.lean.all" > "$here/out/$m.lean.err" || true
cls="$here/out/$m.classes"
javac --release 25 -encoding UTF-8 -cp "$cls" -d "$cls" "$here/harness/Show.java" "$here/harness/$h.java"
java -cp "$cls" "$@" "$h" > "$here/out/$m.java.txt" 2> "$here/out/$m.java.err" || true
if diff "$here/out/$m.lean.txt" "$here/out/$m.java.txt" > "$here/out/$m.diff"; then
  echo "$m: Java agrees with Lean on $(wc -l < "$here/out/$m.lean.txt") lines"
else
  echo "$m: Java differs from Lean (< Lean, > Java):"; cat "$here/out/$m.diff"
fi
