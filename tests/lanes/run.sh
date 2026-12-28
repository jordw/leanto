#!/usr/bin/env bash
# Run lanes (tests/lanes/<lane>.sh) in parallel, in the dev container from the
# repository root: bin/test calls `bin/dev bash tests/lanes/run.sh <lane>...`.
# Each lane's output goes to $LEANTO_LOGS/<lane>.log (default .lake/lanes),
# its result and seconds to <lane>.status; one line per lane is printed as
# it ends, with the end of its log if it failed. At most $LEANTO_PARALLEL
# lanes run at once (default: the number of cores). Exit 1 if any failed.
# A lane still running after $LEANTO_LANE_TIMEOUT seconds (default 1800;
# build: $LEANTO_BUILD_TIMEOUT, default 7200, since a cold Lake build is
# long) is stopped, with everything it started, and fails as "timed out":
# a hang reports its lane and last step instead of waiting forever.
set -uo pipefail
cd /work
logs="${LEANTO_LOGS:-/work/.lake/lanes}"
mkdir -p "$logs"
par="${LEANTO_PARALLEL:-$(nproc)}"
limit="${LEANTO_LANE_TIMEOUT:-1800}"

lane() { # lane <name>: run it, record and print its result
  local name="$1" t0 t status limit="$limit"
  [ "$name" = build ] && limit="${LEANTO_BUILD_TIMEOUT:-7200}"
  t0=$(date +%s)
  timeout -k 10 "$limit" bash "tests/lanes/$name.sh" > "$logs/$name.log" 2>&1 < /dev/null
  status=$?
  t=$(( $(date +%s) - t0 ))
  local timed_out=false
  if [ $status = 124 ] || { [ $status = 137 ] && [ "$t" -ge "$limit" ]; }; then
    timed_out=true
    echo "TIMED OUT: lane $name stopped after ${limit}s (LEANTO_LANE_TIMEOUT), in the last step above" >> "$logs/$name.log"
  fi
  if [ $status = 0 ]; then
    echo "pass $t" > "$logs/$name.status"
    printf 'PASS  %-9s %4ss\n' "$name" "$t"
    # in CI a passing lane's log is not kept: when each step began
    [ -z "${LEANTO_STEP_TIMES:-}" ] || grep -E '^== \[[0-9]+s\]' "$logs/$name.log" | sed "s/^/  $name | /"
  else
    echo "fail $t" > "$logs/$name.status"
    local rel="${logs#/work/}" last
    last="$(grep "^== " "$logs/$name.log" | tail -n 1 | sed "s/^== \\[[0-9]*s\\] //")"
    if $timed_out; then last="$last; TIMED OUT after ${limit}s"; fi
    printf 'FAIL  %-9s %4ss  in step "%s", exit %s; log: %s/%s.log\n%s\n' "$name" "$t" "${last#== }" "$status" \
      "$rel" "$name" "$(tail -n 25 "$logs/$name.log" | sed "s/^/  $name | /")"
  fi
  return $status
}

# elan writes its settings when it is first used in a container: lanes that start at once would read them half written
(cd dev && lean --version > /dev/null)
failed=0
for name in "$@"; do
  [ -f "tests/lanes/$name.sh" ] || { echo "tests/lanes/run.sh: no lane $name" >&2; exit 2; }
  rm -f "$logs/$name.status"
  while [ "$(jobs -rp | wc -l)" -ge "$par" ]; do wait -n || failed=1; done
  lane "$name" &
done
while [ "$(jobs -rp | wc -l)" -gt 0 ]; do wait -n || failed=1; done
# (a lane that ended between two checks above is waited for here)
wait || failed=1
for name in "$@"; do grep -q '^pass' "$logs/$name.status" 2>/dev/null || failed=1; done
exit $failed
