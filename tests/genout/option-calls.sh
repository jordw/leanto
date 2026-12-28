#!/usr/bin/env bash
# A function's optional number on one side of `? :`: Java has no cast that does nothing (-Xlint:cast), no null is made a number, and it says what Lean says.
#   bash tests/genout/option-calls.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/option-calls"; rm -rf "$d"; mkdir -p "$d/out"
fail() { echo "FAIL: $1"; cat "$d/log"; exit 1; }
M=tests.fixtures.machine.OptionCalls
dev_build $M
for l in ts py rb go java rs; do leanto gen $M --to $l --out "$d/$l" --compile > "$d/log" 2>&1 || fail "gen $l"; done
f="$(find "$d/java" -name 'OptionCalls.java')"
p="$(sed -n 's/^package \(.*\);/\1/p' "$f")"
cat > "$d/Main.java" <<J
public class Main { public static void main(String[] a) { System.out.println($p.OptionCalls.report()); } }
J
javac -Xlint:all -Werror -d "$d/out" $(find "$d/java" -name '*.java') "$d/Main.java" > "$d/log" 2>&1 || fail "javac"
printf 'import %s\n#eval IO.println Fixtures.OptionCalls.report\n' $M > "$d/Answers.lean"
(cd dev && lake env lean "$d/Answers.lean") > "$d/lean.txt"
java -cp "$d/out" Main > "$d/java.txt" 2> "$d/log" || fail "java"
cmp "$d/lean.txt" "$d/java.txt" || fail "Java says something else"
echo "genout option-calls: passed"
