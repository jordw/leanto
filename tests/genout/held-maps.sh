#!/bin/bash
# What is in a map, in a set and in an option in an option that a host made is checked, in Python, Ruby and Java, and each node of a map
# once: that a node is remembered only if all below it passed is what the models take for granted of `bad_map`, `map_of` and `badMap`.
# The programs compare with a check that remembers nothing, on maps made at random that share their nodes.
#   bash tests/genout/held-maps.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/held-maps"; rm -rf "$d"; mkdir -p "$d/held"
dev_build tests.fixtures.machine.HeldMaps
leanto gen tests.fixtures.machine.HeldMaps --to py --out "$d/held/py" --to rb --out "$d/held/rb" --to java --out "$d/held/java" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
cp tests/genout/held_maps.py tests/genout/held_maps.rb tests/genout/HeldMapsCheck.java "$d/"
(cd "$d" && python held_maps.py && ruby held_maps.rb && mkdir out && javac -Xlint:-unchecked -d out HeldMapsCheck.java $(find held/java -name '*.java') && java -cp out HeldMapsCheck)
echo "genout what a host's maps hold: passed"
