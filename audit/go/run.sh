#!/bin/sh
# The Go backend audit, end to end (audit/go/REPORT.md). Run inside the dev
# image from the repository root:  bin/dev sh audit/go/run.sh
#   1. lake build of the probe project (probe/: a host project requiring
#      leanto by path); while it elaborates, Lean writes the values it
#      computes to probe/expected/*.txt
#   2. leanto gen Probe --to go --out probe/gen, then go vet (before the
#      fixes, names, useutil, gentree and generic failed to compile: G1,
#      G5, G6, and probe/main was a program: G7); the same for the module
#      Rt (G8) and CaseClash (G9: now refused with a located error)
#   3. (patch_generic.sh, the fix suggested for G1 applied by hand, is no
#      longer needed: G1 is fixed)
#   4. go test -v in driver/: the differential tests (Test{Num,Str,Pos,Char,
#      NumParse,Typing,Alias,Misc,Generic}) must pass; the tests named in
#      REPORT.md fail on purpose, one per finding
set -u
cd "$(dirname "$0")/probe"
mkdir -p expected
lake build 2>&1 | grep -v '^✔' | grep -v '^trace' | grep -v '^info:' | grep -v '^ℹ' | grep -v '^/elan' | grep -v '^backtrace' | grep -v '^Error: index'
rm -rf gen
/work/.lake/build/bin/leanto gen Probe --to go --out gen 2>&1 | grep -v '^wrote'
# G8: a top-level module Rt, generated next to the runtime
(cd gen && go vet ./... 2>&1)
rm -rf rtgen
/work/.lake/build/bin/leanto gen Rt --to go --out rtgen 2>&1 | grep -v '^wrote'
(cd rtgen && go vet ./... 2>&1)
rm -rf rtgen
# G9: two modules differing only in case are refused (exit 1, both named)
/work/.lake/build/bin/leanto gen CaseClash --to go --out casegen 2>&1 | grep -v '^wrote'
rm -rf casegen
if [ "${1:-}" = "--test" ]; then
  cd ../driver && go test -v . 2>&1 | grep -E '^(---|ok|FAIL|PASS)|_test.go:'
fi
