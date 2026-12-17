#!/usr/bin/env bash
# Proofs, then the generated Ruby: loaded with warnings on, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=.lake/rb-new; mkdir -p $out
cp Small/rb/rt.rb $out/
rm -f dev/.lake/build/lib/lean/Small/ShowRb.{trace,olean}  # so that it writes its files again
bin/dev --dev lake build Proofs Small.RbOps Small.ShowRb > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
bin/dev --dev lake env lean --run ../Small/Vectors.lean > $out/ops.json || { head -c 2000 $out/ops.json; exit 1; }
bin/dev --dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json || { head -c 2000 $out/samples.json; exit 1; }
bin/dev ruby -w Small/rb/check.rb
