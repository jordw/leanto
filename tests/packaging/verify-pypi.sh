#!/usr/bin/env bash
# bin/verify-release's pypi piece (lang py's second install, from PyPI once
# leanto-runtime==<version> is published), run against a local simple index
# instead of pypi.org: `bash verify-pypi.sh <scratch dir>`, by lane runtimes (no
# network; 127.0.0.1 is local). The piece itself is not copied here: its
# helpers and pypi_piece are taken out of bin/verify-release, so the test runs
# the code the release check runs.
#   1. an index that lists the wheel (built by runtime/py/pack.sh): the piece
#      installs leanto-runtime==<version> from the file it downloaded from
#      that index and checked against SHA256SUMS, into a fresh venv, and
#      prints the version
#   2. an index without the project: the piece is SKIPPED, and says so
#   3. an index with the project but not this version: SKIPPED, likewise
#   4. an index that cannot be reached: the piece fails, and names the index
#   5. PYPI_TRUSTED_PUBLISHING=enabled with cases 2 and 3: the piece FAILS
#      (once trusted publishing is on, a missing version is a broken release,
#      not a skip)
#   6. an index whose wheel's hash differs from the release's SHA256SUMS:
#      the piece fails, and names SHA256SUMS (the file on PyPI is checked
#      against the release's checksums before anything is installed)
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/verify-pypi" && cd "$1/verify-pypi" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
[ -n "$version" ] || { echo "verify-pypi: no version in lakefile.toml"; exit 1; }
py="$(command -v python)"

# the piece's code: the helpers it uses (begin to the line before the
# per-language functions), die, and the pypi block
block="$d/piece.sh"
{ grep '^die() {' "$root/bin/verify-release"
  sed -n '/^begin() {/,/^# --- one function per language/p' "$root/bin/verify-release" | sed '$d'
  sed -n '/^# BEGIN pypi/,/^# END pypi/p' "$root/bin/verify-release"; } > "$block"
grep -q '^pypi_piece() {' "$block" || { echo "verify-pypi: bin/verify-release has no pypi_piece"; exit 1; }

# a wheel, as the release has it
sh "$root/runtime/py/pack.sh" "$d/dist" > /dev/null
wheel="leanto_runtime-$version-py3-none-any.whl"
[ -f "$d/dist/$wheel" ] || { echo "verify-pypi: no $wheel"; exit 1; }

# a simple index (PEP 503) with a project page per case
idx="$d/index"
mkdir -p "$idx/published/files" "$idx/published/simple/leanto-runtime" \
  "$idx/other/simple/leanto-runtime" "$idx/empty/simple"
cp "$d/dist/$wheel" "$idx/published/files/"
# the release's SHA256SUMS, as bin/verify-release downloaded it (case 6's index
# serves a wheel this does not match)
mkdir -p "$d/dl" "$idx/bad/files" "$idx/bad/simple/leanto-runtime"
(cd "$d/dist" && sha256sum "$wheel") > "$d/dl/SHA256SUMS"
cp "$d/dist/$wheel" "$idx/bad/files/"
printf 'x' >> "$idx/bad/files/$wheel"
printf '<!DOCTYPE html>\n<a href="../../files/%s">%s</a>\n' "$wheel" "$wheel" \
  > "$idx/bad/simple/leanto-runtime/index.html"
printf '<!DOCTYPE html>\n<a href="../../files/%s">%s</a>\n' "$wheel" "$wheel" \
  > "$idx/published/simple/leanto-runtime/index.html"
printf '<!DOCTYPE html>\n<a href="../../files/leanto_runtime-0.0.1-py3-none-any.whl">leanto_runtime-0.0.1-py3-none-any.whl</a>\n' \
  > "$idx/other/simple/leanto-runtime/index.html"

port="$(python -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')"
python -m http.server "$port" --bind 127.0.0.1 --directory "$idx" > "$d/http.log" 2>&1 &
srv=$!
trap 'kill $srv 2>/dev/null || true' EXIT INT TERM
i=0
until curl -fsS -o /dev/null "http://127.0.0.1:$port/empty/simple/" 2>/dev/null; do
  i=$((i + 1)); [ "$i" -lt 100 ] || { echo "verify-pypi: the local index did not start"; cat "$d/http.log"; exit 1; }
  sleep 0.1
done
base="http://127.0.0.1:$port"

# run_piece <index>: the piece against that index, in a subshell as the
# release check runs it (die exits). Sets the outputs the cases read.
run_piece() {
  (
    set -euo pipefail
    d="$d"; version="$version"
    STEPF="$d/step"; PIECEF="$d/pieces"; : > "$PIECEF"
    . "$block"
    LEANTO_PYPI_INDEX="$1"
    pypi_piece "$py"
    echo "NOTE: $pypi_note"
    [ ! -s "$PIECEF" ] || echo "SKIP: $(cat "$PIECEF")"
  )
}

fail() { echo "verify-pypi: $*" >&2; exit 1; }

# 1. published: installed from the index, and printed
out="$(run_piece "$base/published/simple" 2>&1)" || { echo "$out"; fail "case 1 (published) failed"; }
echo "$out" | grep -q "^NOTE: $version from PyPI (leanto-runtime==$version)\$" \
  || { echo "$out"; fail "case 1: the piece did not install and print $version"; }
echo "$out" | grep -q '^SKIP:' && { echo "$out"; fail "case 1 skipped an install"; }
echo "$out" | grep -q 'SHA256SUMS-checked' \
  || { echo "$out"; fail "case 1: the piece did not install the SHA256SUMS-checked file"; }
echo "verify-pypi: published: installed $version from the checked file the index served, and imported it"

# 2. the project is not on the index
out="$(run_piece "$base/empty/simple" 2>&1)" || { echo "$out"; fail "case 2 (not on PyPI) failed"; }
echo "$out" | grep -q '^NOTE: SKIPPED (not on PyPI)$' || { echo "$out"; fail "case 2: not skipped"; }
echo "$out" | grep -q "^SKIP: pypi: SKIPPED, leanto-runtime is not on PyPI\$" \
  || { echo "$out"; fail "case 2: the skip is not said in the piece's list"; }
echo "verify-pypi: not on PyPI: SKIPPED, and said so"

# 3. the project is there, without this version
out="$(run_piece "$base/other/simple" 2>&1)" || { echo "$out"; fail "case 3 (other versions) failed"; }
echo "$out" | grep -q "^NOTE: SKIPPED ($version not on PyPI)\$" || { echo "$out"; fail "case 3: not skipped"; }
echo "verify-pypi: project without $version: SKIPPED"

# 4. the index cannot be reached: a failure, naming the index (port 1 refuses)
if out="$(run_piece "http://127.0.0.1:1/simple" 2>&1)"; then
  echo "$out"; fail "case 4: an unreachable index did not fail"
fi
echo "$out" | grep -q 'PyPI: http://127.0.0.1:1/simple/leanto-runtime/ answered HTTP 000' \
  || { echo "$out"; fail "case 4: the failure does not name the index"; }
echo "verify-pypi: an unreachable index fails, and names it"

# 5. trusted publishing enabled: a missing version fails, in both shapes
for idx in "$base/empty/simple" "$base/other/simple"; do
  if out="$(PYPI_TRUSTED_PUBLISHING=enabled run_piece "$idx" 2>&1)"; then
    echo "$out"; fail "case 5 ($idx, PYPI_TRUSTED_PUBLISHING=enabled): a missing version did not fail"
  fi
  echo "$out" | grep -q 'PYPI_TRUSTED_PUBLISHING=enabled' \
    || { echo "$out"; fail "case 5 ($idx): the failure does not name PYPI_TRUSTED_PUBLISHING"; }
done
echo "verify-pypi: PYPI_TRUSTED_PUBLISHING=enabled: a missing version fails, not skips"

# 6. the PyPI file's hash differs from the release's SHA256SUMS
if out="$(run_piece "$base/bad/simple" 2>&1)"; then
  echo "$out"; fail "case 6 (hash mismatch): the piece installed a wheel SHA256SUMS does not match"
fi
echo "$out" | grep -q 'SHA256SUMS' \
  || { echo "$out"; fail "case 6: the failure does not name SHA256SUMS"; }
echo "verify-pypi: a wheel whose hash differs from SHA256SUMS fails, and names it"
echo "verify-pypi: bin/verify-release's pypi piece: published installs, not-published skips (unless trusted publishing is enabled), a broken index or a hash mismatch fails (local index, no network)"
