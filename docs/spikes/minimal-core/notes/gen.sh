#!/usr/bin/env bash
# gen.sh <Module> <lang> <mode 0|1|2> <outdir under /work/leanto/.lake/mc> [extra leanto args]
set -e
mod=$1; lang=$2; mode=$3; out=$4; shift 4
cd /work/leanto
bin/dev --dev bash -c "LEANTO_MINIMAL_CORE=$mode lake env ../.lake/build/bin/leanto --root .. gen $mod --to $lang --out /work/.lake/mc/$out $* 2>&1 | grep -v '^wrote' | grep -v 'cost lint' | cut -c1-220"
