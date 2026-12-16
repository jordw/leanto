#!/bin/bash
# valex.sh outdir Mod...: leanto validate --verbose per module, one summary line each
out=$1; shift; mkdir -p $out; cd /work/leanto
for m in "$@"; do
  bin/dev --dev bash -c "/work/.lake/peak.sh lake exe leanto validate --verbose $m" > $out/$m.txt 2> $out/$m.err
  echo "$m: $(grep -o '[0-9]* of [0-9]* exported functions proved' $out/$m.txt | tail -1) $(tail -1 $out/$m.err)"
done
