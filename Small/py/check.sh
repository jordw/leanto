#!/usr/bin/env bash
# Proofs, then the generated Python: type-checked twice, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=.lake/py-new; mkdir -p $out/gen
cp Leanto/Small/py/rt.py $out/gen/; touch $out/gen/__init__.py; cp tests/py/pyrightconfig.json $out/
rm -f dev/.lake/build/lib/lean/Small/ShowPy.{trace,olean}  # so that it writes its files again
bin/dev --dev lake build Proofs Leanto.Small.PyOps Small.ShowPy > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
bin/dev bash -c "cd $out && mypy --strict --cache-dir ../mypy-small gen && pyright"
bin/dev --dev lake env lean --run ../Small/Vectors.lean > $out/ops.json || { head -c 2000 $out/ops.json; exit 1; }
bin/dev --dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json || { head -c 2000 $out/samples.json; exit 1; }
bin/dev python Small/py/check.py
