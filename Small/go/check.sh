#!/usr/bin/env bash
# Proofs, then the generated Go: compiled, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash Small/go/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/go-new; rm -rf $out/rt $out/check; mkdir -p $out/rt $out/check
cp Leanto/Small/go/rt/*.go $out/rt/; cp Small/go/check/*.go $out/check/
printf 'module leanto\n\ngo 1.23\n' > $out/go.mod
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/Small/ShowGo.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Small.GoOps Small.ShowGo > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
# rt/num.go is the proved number code of the old runtime
"$(command -v python3 || command -v python)" - <<'PY'
new = open("Leanto/Small/go/rt/num.go").read().split("\n)\n", 1)[1]
old = open("runtime/go/rt/rt.go").read()
for part in new.strip().split("\n\n"):
    assert part.strip() in old, "not in runtime/go/rt/rt.go:\n" + part
PY
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../Small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../Small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
bash -c "cd $out && { [ -z \"\$(gofmt -l .)\" ] || { gofmt -d .; exit 1; }; } && go vet ./... && go test -race ./rt && go run ./check ops.json samples.json"
