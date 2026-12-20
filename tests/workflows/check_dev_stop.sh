#!/usr/bin/env bash
# bin/dev without a terminal: stdin reaches the container, its exit code is
# bin/dev's, and terminating bin/dev stops the container by name. Uses a
# stand-in docker that logs its calls; no container starts.
set -euo pipefail
src="$(cd "$(dirname "$0")/../.." && pwd)"
t="$(mktemp -d "${TMPDIR:-/tmp}/leanto-devstop.XXXXXX")"
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/fakebin"
cat > "$t/fakebin/docker" <<FAKE
#!/usr/bin/env bash
echo "\$*" >> "$t/calls"
case "\$1" in
  run) last="\${@: -1}"
       case "\$last" in stdin) cat ;; exit7) exit 7 ;; wait) sleep 30 ;; esac ;;
esac
exit 0
FAKE
chmod +x "$t/fakebin/docker"
export PATH="$t/fakebin:$PATH" LEANTO_DEV_IMAGE=leanto-dev:test
fail() { echo "FAIL: $*" >&2; exit 1; }

[ "$(echo hello | "$src/bin/dev" stdin)" = hello ] || fail "stdin did not reach the container"
set +e; "$src/bin/dev" exit7 </dev/null; rc=$?; set -e
[ $rc = 7 ] || fail "exit code $rc, not the container's 7"

: > "$t/calls"
"$src/bin/dev" wait </dev/null & dev=$!
for _ in $(seq 50); do grep -q -- "--name leanto-dev-" "$t/calls" 2>/dev/null && break; sleep 0.1; done
kill -TERM "$dev"; wait "$dev" 2>/dev/null || true
name=$(grep -o -- "--name leanto-dev-[0-9]*-[0-9]*" "$t/calls" | tail -1 | cut -d' ' -f2)
[ -n "$name" ] || fail "the container was not named: $(cat "$t/calls")"
grep -qx "stop -t 5 $name" "$t/calls" || fail "terminating bin/dev did not stop $name: $(cat "$t/calls")"
pkill -f "$t/fakebin/docker" 2>/dev/null || true
echo "bin/dev: stdin and exit code pass through; terminating it stops its container"
