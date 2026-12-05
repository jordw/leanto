#!/bin/sh
# The Go backend audit, end to end (audit/go/REPORT.md). Run inside the dev
# image from the repository root:  bin/dev sh audit/go/run.sh
#   1. lake build of the probe project (probe/: a host project requiring
#      leanto by path); while it elaborates, Lean writes the values it
#      computes to probe/expected/*.txt
#   2. leanto gen Probe --to go --out probe/gen, then go vet: the packages
#      names, useutil, gentree and generic fail to compile (findings
#      G1, G5, G6); `go build ./...` also fails on probe/main (G7)
#   3. patch_generic.sh: the fix suggested for G1, applied by hand to
#      probe/gen/probe/generic, so its differential test can run
#   4. go test -v in driver/: the differential tests (Test{Num,Str,Pos,Char,
#      NumParse,Typing,Alias,Misc,Generic}) must pass; the tests named in
#      REPORT.md fail on purpose, one per finding
set -u
cd "$(dirname "$0")/probe"
lake build 2>&1 | grep -v '^✔' | grep -v '^trace' | grep -v '^info:' | grep -v '^ℹ' | grep -v '^/elan' | grep -v '^backtrace' | grep -v '^Error: index'
rm -rf gen
/work/.lake/build/bin/leanto gen Probe --to go --out gen 2>&1 | grep -v '^wrote'
(cd gen && go vet ./... 2>&1)
sh ../patch_generic.sh
if [ "${1:-}" = "--test" ]; then
  cd ../driver && go test -v . 2>&1 | grep -E '^(---|ok|FAIL|PASS)|_test.go:'
fi
