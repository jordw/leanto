#!/bin/bash
d=$1
grep -h '^Examples[^ ]* \(proved\|tested\)' $d/*.txt | awk '{print $1, $2}' | sort -u > $d.list
echo "Examples: $(grep -c ' proved' $d.list) of $(wc -l < $d.list) proved"
