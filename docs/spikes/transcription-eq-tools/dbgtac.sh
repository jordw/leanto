#!/bin/bash
# dbgtac.sh Mod Fn 'tactic with FS GS NORM'
cd /work/leanto
bin/dev --dev bash -c "LEANTO_DEBUG_FN=$2 LEANTO_DEBUG_TAC='$3' lake exe leanto validate $1" 2>~/scratch/dbgtac.out >/dev/null
awk '/error|unsolved/{p=1} /warning:/{p=0} p' ~/scratch/dbgtac.out | head -${4:-60} | cut -c1-220
