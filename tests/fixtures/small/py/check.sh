#!/usr/bin/env bash
# Proofs, then the generated Python: type-checked twice, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/py/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/py-new; mkdir -p $out/gen
cp Leanto/Backend/Python/rt.py $out/gen/; touch $out/gen/__init__.py; cp tests/fixtures/small/config/pyrightconfig.json $out/
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/ShowPy.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Backend.Python.PyOps tests.fixtures.small.ShowPy > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
bash -c "cd $out && mypy --strict --cache-dir ../mypy-small gen && pyright"
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
python tests/fixtures/small/py/check.py
