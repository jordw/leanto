#!/usr/bin/env bash
# bin/test takes .lake/bin-test.lock: a second run in the same checkout
# waits while the first is alive, and a lock whose owner is gone is taken
# over. Runs on a copy of bin/ and tests/lanes/ with a stand-in docker, so
# no container starts and the checkout's own .lake is untouched.
set -euo pipefail
src="$(cd "$(dirname "$0")/../.." && pwd)"
t="$(mktemp -d "${TMPDIR:-/tmp}/leanto-lock.XXXXXX")"
trap 'kill "${holder:-}" 2>/dev/null || true; rm -rf "$t"' EXIT
mkdir -p "$t/repo/tests" "$t/fakebin"
cp -R "$src/bin" "$src/docker" "$t/repo/"; cp -R "$src/tests/lanes" "$t/repo/tests/"
(cd "$t/repo" && git init -q && git add -A && git -c user.name=t -c user.email=t@t commit -qm t)
printf '#!/bin/sh\nexit 0\n' > "$t/fakebin/docker"; chmod +x "$t/fakebin/docker"
export PATH="$t/fakebin:$PATH" LEANTO_CACHE="$t/cache"
lock="$t/repo/.lake/bin-test.lock"
fail() { echo "FAIL: $*" >&2; exit 1; }

# a live holder: the second run waits (still running after 7 s, says why)
mkdir -p "$lock"; sleep 60 & holder=$!; echo "$holder" > "$lock/pid"
set +e; timeout 7 "$t/repo/bin/test" --lang workflows > "$t/out1" 2>&1; rc=$?; set -e
[ $rc = 124 ] || fail "bin/test did not wait for a live lock (exit $rc): $(cat "$t/out1")"
grep -q "another bin/test is running here (pid $holder); waiting" "$t/out1" || fail "no waiting message: $(cat "$t/out1")"
[ "$(cat "$lock/pid")" = "$holder" ] || fail "the waiting run touched the holder's lock"

# the holder is gone: the lock is taken over, and released at exit
kill "$holder"; wait "$holder" 2>/dev/null || true
set +e; timeout 60 "$t/repo/bin/test" --lang workflows > "$t/out2" 2>&1; rc=$?; set -e
[ $rc != 124 ] || fail "bin/test did not take over a stale lock: $(cat "$t/out2")"
! grep -q "waiting" "$t/out2" || fail "waited on a stale lock: $(cat "$t/out2")"
[ ! -e "$lock" ] || fail "the lock was not released at exit"
echo "bin/test lock: a second run waits, a stale lock is taken over, the lock is released"
