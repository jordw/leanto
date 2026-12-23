#!/usr/bin/env bash
# Proofs, then the generated Go: compiled, and compared with Lean's own answers.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
# (in the dev image: tests/lanes/<lane>.sh, or bin/dev bash tests/fixtures/small/go/check.sh)
dev() { (cd dev && "$@"); }
out=.lake/go-new; rm -rf $out/rt $out/check; mkdir -p $out/rt $out/check
cp Leanto/Backend/Go/rt/*.go $out/rt/; cp tests/fixtures/small/go/check/*.go $out/check/
printf 'module leanto\n\ngo 1.23\n' > $out/go.mod
if [ -z "${SMALL_BUILT:-}" ]; then  # (lane build has built it)
  rm -f dev/.lake/build/lib/lean/tests/fixtures/small/ShowGo.{trace,olean}  # so that it writes its files again
  dev lake build Proofs Leanto.Backend.Go.GoOps tests.fixtures.small.ShowGo > $out/build.log 2>&1 || { grep -A5 error $out/build.log; exit 1; }
fi
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/ops.json $out/ops.json; else dev lake env lean --run ../tests/fixtures/small/Vectors.lean > $out/ops.json; fi; } || { head -c 2000 $out/ops.json; exit 1; }
{ if [ -n "${SMALL_BUILT:-}" ]; then cp .lake/vectors/samples.json $out/samples.json; else dev lake env lean --run ../tests/fixtures/small/SampleVectors.lean > $out/samples.json; fi; } || { head -c 2000 $out/samples.json; exit 1; }
# At once: the generated code, and that the model that the proofs will be about gives what Go's programs give (functions made at
# random; a module of its own, for gofmt and vet don't look at it), and that leanto reads Go as Go's own parser does
{ bash -c "cd $out && { [ -z \"\$(gofmt -l .)\" ] || { gofmt -d .; exit 1; }; } && go vet ./... && go test -race ./rt && go run ./check ops.json samples.json"; } & a=$!
{ m=.lake/go-model; mkdir -p $m/rt $m/check && cp Leanto/Backend/Go/rt/{rt,num,chars}.go $m/rt/ && cp $out/go.mod $m/ &&
  { dev lake env lean --run ../tests/fixtures/small/RandomGo.lean > $m/check/main.go || { head -c 2000 $m/check/main.go; false; }; } &&
  bash -c "cd $m && go run ./check"; } & b=$!
{ r=.lake/go-read; mkdir -p $r/read && cp tests/fixtures/small/go/read/main.go $r/read/ && cp $out/go.mod $r/ && read() { dev lake env lean --run ../tests/fixtures/small/ReadGo.lean "$@"; } &&
  { read random 6000 > $r/random.jsonl & read files "$PWD"/$out/*/*.go > $r/files.jsonl && wait $!; } &&
  bash -c "cd $r && go build -o reads ./read && ./reads random.jsonl 2500 && ./reads files.jsonl 800"; } & c=$!
# (and that the model of the runtime's own text gives what Go gives, of lists that share memory)
{ t=.lake/go-rt; mkdir -p $t/rt $t/check && cp Leanto/Backend/Go/rt/{rt,num,chars}.go $t/rt/ && cp $out/go.mod $t/ &&
  { dev lake env lean --run ../tests/fixtures/small/RandomRtGo.lean > $t/check/main.go || { head -c 2000 $t/check/main.go; false; }; } &&
  bash -c "cd $t && go run ./check"; } & d=$!
failed=0; for p in $a $b $c $d; do wait $p || failed=1; done; exit $failed
