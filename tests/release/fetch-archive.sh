#!/usr/bin/env bash
# Prove a host project downloads leanto's build archive instead of compiling:
#   tests/release/fetch-archive.sh <dist/leanto-<platform>.tar.gz>
# (bin/release writes it; verify.yml's release job runs this on it; it publishes
# nothing and needs no network beyond localhost).
#
# The archive is served from a local http server laid out like a GitHub
# release (/releases/download/<tag>/<archive>). A scratch clone of this
# checkout is committed with releaseRepo pointing there and tagged; a fresh
# host requires that tag, and `lake build Leanto leanto` must
#   1. download and unpack the archive (Lake logs "unpacking"),
#   2. compile no Leanto module (no "Built Leanto." line, no "Compiling"),
#   3. leave a working bin/leanto (`leanto --version`), and
# with no archive served, Lake must warn and compile (the fallback), checked
# on one module (the host's build is stopped at the first one).
# Needs lake, git, curl, python on PATH; run in the dev image for a Linux archive.
set -euo pipefail
archive="${1:?usage: tests/release/fetch-archive.sh <leanto-<platform>.tar.gz>}"
archive="$(cd "$(dirname "$archive")" && pwd)/$(basename "$archive")"
root="$(cd "$(dirname "$0")/../.." && pwd)"
work="$(mktemp -d -t leanto-fetch.XXXXXX)"
trap 'kill "${srv:-}" 2>/dev/null || true; rm -rf "$work"' EXIT
tag=v0.0.0-archive-test
port="${LEANTO_FETCH_PORT:-8765}"
t0() { date +%s.%N; }
since() { awk -v a="$1" -v b="$(date +%s.%N)" 'BEGIN{printf "%.1f", b-a}'; }

# the release's file layout, served locally
mkdir -p "$work/srv/releases/download/$tag"
cp "$archive" "$work/srv/releases/download/$tag/$(basename "$archive")"
py="$(command -v python3 || command -v python)"
(cd "$work/srv" && exec "$py" -I -m http.server "$port" --bind 127.0.0.1 >"$work/http.log" 2>&1) &
srv=$!
up=false
for _ in $(seq 50); do curl -fs "http://127.0.0.1:$port/" >/dev/null 2>&1 && { up=true; break; }; sleep 0.1; done
$up || { echo "FAIL: the local release server did not start:"; cat "$work/http.log"; exit 1; }

# a scratch copy of the tracked files at HEAD, releaseRepo pointing at the server
git -C "$root" archive --prefix=leanto/ HEAD | tar -x -C "$work"
sed -i "s|^releaseRepo = .*|releaseRepo = \"http://127.0.0.1:$port\"|" "$work/leanto/lakefile.toml"
grep -q "127.0.0.1:$port" "$work/leanto/lakefile.toml"
git -C "$work/leanto" init -q -b main
git -C "$work/leanto" -c user.name=t -c user.email=t@t add -A
git -C "$work/leanto" -c user.name=t -c user.email=t@t commit -qm scratch
git -C "$work/leanto" tag "$tag"

host() {  # host <dir>: a fresh project requiring leanto at the tag
  mkdir -p "$1"; cp "$root/lean-toolchain" "$1/"
  printf 'name = "host"\n\n[[require]]\nname = "leanto"\ngit = "%s"\nrev = "%s"\n' "$work/leanto" "$tag" > "$1/lakefile.toml"
}

echo "== with the archive: lake build Leanto leanto"
host "$work/h1"; cd "$work/h1"
lake update >/dev/null 2>&1
s=$(t0); lake build Leanto leanto >"$work/h1.log" 2>&1 || { cat "$work/h1.log"; exit 1; }
echo "   $(since "$s") s"
sed "s/^/   lake: /" "$work/h1.log" | head -12
grep -q "GET /releases/download/$tag/$(basename "$archive")" "$work/http.log" || { echo "the archive was not requested"; exit 1; }
# Lake keeps what it downloaded beside the package's build
ls .lake/packages/leanto/.lake/leanto-*.tar.gz >/dev/null || { echo "FAIL: Lake did not download the archive"; exit 1; }
if grep -qE "Built Leanto\.|Compiling|Linking|failed to fetch" "$work/h1.log"; then
  echo "FAIL: leanto was compiled although the archive was served"; cat "$work/h1.log"; exit 1; fi
bin=.lake/packages/leanto/.lake/build/bin/leanto
got="$("$bin" --version)"; echo "   $got"
case "$got" in "leanto "*) ;; *) echo "FAIL: leanto --version: $got"; exit 1;; esac
lake exe leanto --version >/dev/null

echo "== without the archive (the fallback): a module must be compiled"
rm -rf "$work/srv/releases"
host "$work/h2"; cd "$work/h2"
lake update >/dev/null 2>&1
timeout 120 lake build Leanto.Host >"$work/h2.log" 2>&1 || true
grep -E "failed to fetch GitHub release" "$work/h2.log" | head -1
grep -qE "Built Leanto\.|Compiling" "$work/h2.log" || { echo "FAIL: no fallback compile"; cat "$work/h2.log"; exit 1; }
echo "OK: archive fetched instead of compiled; fallback compiles"
