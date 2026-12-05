#!/bin/sh
# Two Java libraries generated separately, with different `--package`
# prefixes, on one classpath (audit K1: without prefixes both shipped
# `lean.Lean` and `leanto.rt`, and one broke the other with
# NoSuchMethodError). Run in the dev package's image by bin/test:
#   sh tests/java/packages/run.sh <scratch dir>
# 1. --runtime file: each library has its own runtime under its prefix
# 2. --runtime package: both on one runtime (compiled from runtime/java, as
#    its jar is), their helpers still apart
set -eu
root="$(cd "$(dirname "$0")/../../.." && pwd)"
d="$(mkdir -p "$1/packages" && cd "$1/packages" && pwd)"
rm -rf "$d"/*
jc() { javac --release 21 -Xlint:all -Werror -encoding UTF-8 "$@"; }
gen() { # gen <module> <prefix> <out> <runtime>
  (cd "$root/dev" && lake exe leanto gen "$1" --to java --out "$3" --package "$2" --runtime "$4" > /dev/null)
}
# without prefixes the two collide (both have lean.Lean and leanto.rt)
(cd "$root/dev" && lake exe leanto gen Fixtures.Cases --to java --out "$d/plain/a" > /dev/null &&
  lake exe leanto gen Examples.Semver --to java --out "$d/plain/b" > /dev/null)
if jc -d "$d/plain/classes" $(find "$d/plain/a" "$d/plain/b" -name '*.java' | sort) > "$d/plain.txt" 2>&1 ||
    ! grep -q 'duplicate class: lean.Lean' "$d/plain.txt"; then
  cat "$d/plain.txt"; echo "packages: two unprefixed libraries did not collide (the test proves nothing)"; exit 1
fi
for mode in file package; do
  gen Fixtures.Cases a.one "$d/$mode/a" "$mode"
  gen Examples.Semver b.two "$d/$mode/b" "$mode"
  # nothing outside the prefixes
  for t in a b; do
    p="$( [ $t = a ] && echo a/one || echo b/two )"
    if find "$d/$mode/$t" -name '*.java' | grep -v "^$d/$mode/$t/$p/" | grep -q .; then
      echo "packages ($mode): files outside $p:"; find "$d/$mode/$t" -name '*.java' | grep -v "/$p/"; exit 1
    fi
  done
  cp="$d/$mode/classes"; mkdir -p "$d/$mode/classes"
  if [ $mode = package ]; then
    jc -d "$d/rt" $(find "$root/runtime/java/leanto" -name '*.java' | sort)
    cp="$cp:$d/rt"
  fi
  # one javac run, one output directory: the two libraries side by side
  jc -cp "$cp" -d "$d/$mode/classes" $(find "$d/$mode/a" "$d/$mode/b" -name '*.java' | sort) \
    "$root/tests/java/packages/Main.java" "$root/tests/java/Json.java"
  # (the cases' panics print to stderr, as Lean's do)
  out="$(java -cp "$cp" Main "$root/tests/vectors" 2> "$d/$mode/stderr.txt")" ||
    { grep -v '^PANIC\|^Error\|^no first' "$d/$mode/stderr.txt"; exit 1; }
  echo "packages: --runtime $mode: two libraries (a.one, b.two) on one classpath: $out"
done
