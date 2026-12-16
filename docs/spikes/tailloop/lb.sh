#!/bin/bash
# build a dev module, print errors (and warnings of Passes/Rel files) only
cd /work/leanto
bin/dev --dev lake build "$@" > /tmp/claude-1000/-work-leanto/8e09f92c-d742-4448-84cc-b963f930284f/scratchpad/lb.log 2>&1
rc=$?
grep -E "^error|Passes/Rel.*(error|warning)|error:" -A12 /tmp/claude-1000/-work-leanto/8e09f92c-d742-4448-84cc-b963f930284f/scratchpad/lb.log | grep -v "deprecated\|Hint\|̵" | head -${LINES_MAX:-80}
echo "rc=$rc"; tail -1 /tmp/claude-1000/-work-leanto/8e09f92c-d742-4448-84cc-b963f930284f/scratchpad/lb.log
