#!/bin/sh
# Regenerate the probes' Java and compile/run them (inside the dev image:
#   bin/dev sh audit/java/run.sh <Module> [javac flags...]
# Writes audit/java/out/<Module>/ (generated) and audit/java/out/<Module>.classes.
set -eu
cd "$(dirname "$0")/probe"
m="$1"; shift
lake build -q "$m" 2>&1 | grep -v '^info' || true
out="../out/$m"
rm -rf "$out" && mkdir -p "$out"
lake exe leanto gen "$m" --to java --out "$out" > /dev/null
# compile as bin/test does (plus any extra flags given)
mkdir -p "$out.classes"
javac --release 25 -Xlint:all -Werror -encoding UTF-8 "$@" -d "$out.classes" $(find "$out" -name "*.java" | sort)
