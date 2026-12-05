#!/bin/sh
# Run every repro against main's output (probe/out) and the merged tree's
# (probe/out-merged): audit/ts/check.sh [out|out-merged] (default: both). Needs node >= 23
# (runs .ts directly) on the host; tsc runs in the dev image (strict.sh).
set -u
cd "$(dirname "$0")"
for d in ${1:-out out-merged}; do
  echo "################ $d"
  ln -sfn "$d" probe/cur
  for t in num str data misc fields deep codec boundary hostmaps; do echo "== $t.test.ts"; node "$t.test.ts" 2>&1 | grep -v "^PANIC\|^Error: index"; done
  if [ "$d" = out-merged ]; then
    for t in gen; do echo "== $t.test.ts"; node "$t.test.ts"; done
    echo "== alias.test.ts"; node alias.test.ts out-merged
    echo "== alias2.test.ts"; node alias2.test.ts out-merged
    echo "== perf.test.ts"; node --expose-gc perf.test.ts out-merged
    echo "== utf8cache.test.ts"; node --expose-gc utf8cache.test.ts
  fi
done
