#!/usr/bin/env bash
# Every definition of the replayed suites (Fixtures/Replay*.lean) lowers from
# leanto's own LCNF stage (`early`: no inlining). When that fails (a list
# literal or a `do` block too long: "maximum recursion depth"), leanto falls
# back to the LCNF Lean stored after its own inlining, where a case's call can
# be inlined and folded into a constant: the case would no longer run the
# function it names. Split the suite into shorter sections instead.
# Run in the dev container, from the repository root (lane build does).
set -euo pipefail
names=()
for f in Fixtures/Replay.lean Fixtures/Replay/*.lean; do
  ns="$(sed -n 's/^namespace \(.*\)$/\1/p' "$f" | head -n 1)"
  while read -r d; do names+=("$ns.$d"); done < <(sed -n 's/^\(@\[leanto\] \)\{0,1\}def \([A-Za-z0-9_]*\).*/\2/p' "$f")
done
out="$(cd dev && lake exe leanto --root .. dump-lcnf Fixtures.Replay.All --stage early "${names[@]}" 2>&1)"
if bad="$(echo "$out" | grep '^-- Fixtures\.Replay.*: error')"; then
  echo "$bad" | sort -u >&2
  echo "these replay definitions do not lower without Lean's inlining: split them into shorter sections (tests/replay/check-early.sh)" >&2
  exit 1
fi
echo "${#names[@]} definitions lower from leanto's own stage"
