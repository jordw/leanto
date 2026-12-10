#!/usr/bin/env bash
# bin/verify-release's crates piece (lang rs's second install, from crates.io
# once leanto-runtime==<version> is published), run against a local stub of
# the crates.io sparse index and download host instead of crates.io:
# `bash verify-crates.sh <scratch dir>`, by lane runtimes (no network;
# 127.0.0.1 is local). The piece itself is not copied here: its helpers and
# crates_piece are taken out of bin/verify-release, so the test runs the code
# the release check runs.
#   1. an index that lists this version (with the .crate's checksum): the
#      piece checks the downloaded .crate against the release's SHA256SUMS,
#      installs leanto-runtime from that .crate through a path override of
#      the cargo pin (the registry entry itself was just checked), and prints the
#      version
#   2. an index without the project (404): the piece is SKIPPED, and says so
#   3. an index with the project but not this version: SKIPPED, likewise
#   4. an index that cannot be reached: the piece fails, and names the index
#   5. CRATES_TRUSTED_PUBLISHING=enabled with cases 2 and 3: the piece FAILS
#      (once trusted publishing is on, a missing version is a broken release,
#      not a skip)
#   6. a .crate whose hash differs from the release's SHA256SUMS: the piece
#      fails, and names SHA256SUMS (the file crates.io serves is checked
#      against the release's checksums before anything is installed)
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/verify-crates" && cd "$1/verify-crates" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
[ -n "$version" ] || { echo "verify-crates: no version in lakefile.toml"; exit 1; }

# the piece's code: die, the helpers it uses, and the crates block
block="$d/piece.sh"
{ grep '^die() {' "$root/bin/verify-release"
  sed -n '/^begin() {/,/^# --- one function per language/p' "$root/bin/verify-release" | sed '$d'
  sed -n '/^# BEGIN crates/,/^# END crates/p' "$root/bin/verify-release"; } > "$block"
grep -q '^crates_piece() {' "$block" || { echo "verify-crates: bin/verify-release has no crates_piece"; exit 1; }

# a .crate, as the release has it
cargo package -q --offline --allow-dirty --exclude-lockfile \
  --target-dir "$d/target" --manifest-path "$root/runtime/rs/Cargo.toml"
crate="leanto-runtime-$version.crate"
[ -f "$d/target/package/$crate" ] || { echo "verify-crates: no $crate"; exit 1; }
cksum="$(sha256sum "$d/target/package/$crate" | awk '{ print $1 }')"

# the release's SHA256SUMS, as bin/verify-release downloaded it (case 6's
# index serves a .crate this does not match)
mkdir -p "$d/dl"
(cd "$d/target/package" && sha256sum "$crate") > "$d/dl/SHA256SUMS"

# a stub index (the sparse index's layout) with a download host per case
mkindex() { # <case dir> <vers> <cksum>: index/le/an/leanto-runtime, files/<crate>
  mkdir -p "$1/index/le/an" "$1/files"
  printf '{"name":"leanto-runtime","vers":"%s","cksum":"%s","features":{},"yanked":false}\n' "$2" "$3" \
    > "$1/index/le/an/leanto-runtime"
  cp "$d/target/package/$crate" "$1/files/"
}
mkdir -p "$d"/{published,other,empty,bad}
mkindex "$d/published" "$version" "$cksum"
mkindex "$d/other" "0.0.1" "$cksum"
mkindex "$d/bad" "$version" "$cksum"
printf 'x' >> "$d/bad/files/$crate"
mkdir -p "$d/empty/index" "$d/empty/files"

port="$(python -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')"
python -m http.server "$port" --bind 127.0.0.1 --directory "$d" > "$d/http.log" 2>&1 &
srv=$!
trap 'kill $srv 2>/dev/null || true' EXIT INT TERM
i=0
until curl -fsS -o /dev/null "http://127.0.0.1:$port/empty/index/" 2>/dev/null; do
  i=$((i + 1)); [ "$i" -lt 100 ] || { echo "verify-crates: the local index did not start"; cat "$d/http.log"; exit 1; }
  sleep 0.1
done
base="http://127.0.0.1:$port"

# run_piece <case dir>: the piece against that case's stub, in a subshell as
# the release check runs it (die exits). LEANTO_CRATES_INDEX / _DOWNLOAD
# point at the stub; the piece installs the downloaded .crate through a path
# override of its pin, which needs no network.
run_piece() {
  (
    set -euo pipefail
    d="$d"; version="$version"
    STEPF="$d/step"; PIECEF="$d/pieces"; : > "$PIECEF"
    . "$block"
    LEANTO_CRATES_INDEX="${LEANTO_CRATES_INDEX:-$base/$1/index}"
    LEANTO_CRATES_DOWNLOAD="${LEANTO_CRATES_DOWNLOAD:-$base/$1/files}"
    crates_piece
    echo "NOTE: $crates_note"
    [ ! -s "$PIECEF" ] || echo "SKIP: $(cat "$PIECEF")"
  )
}

fail() { echo "verify-crates: $*" >&2; exit 1; }

# 1. published: checked against SHA256SUMS, installed, printed
out="$(run_piece published 2>&1)" || { echo "$out"; fail "case 1 (published) failed"; }
echo "$out" | grep -q "^NOTE: $version from crates.io (leanto-runtime $version)\$" \
  || { echo "$out"; fail "case 1: the piece did not install and print $version"; }
echo "$out" | grep -q '^SKIP:' && { echo "$out"; fail "case 1 skipped an install"; }
echo "verify-crates: published: installed $version from the stub index and printed it"

# 2. the project is not on the index
out="$(run_piece empty 2>&1)" || { echo "$out"; fail "case 2 (not on crates.io) failed"; }
echo "$out" | grep -q '^NOTE: SKIPPED (not on crates.io)$' || { echo "$out"; fail "case 2: not skipped"; }
echo "$out" | grep -q "^SKIP: crates: SKIPPED, leanto-runtime is not on crates.io\$" \
  || { echo "$out"; fail "case 2: the skip is not said in the piece's list"; }
echo "verify-crates: not on crates.io: SKIPPED, and said so"

# 3. the project is there, without this version
out="$(run_piece other 2>&1)" || { echo "$out"; fail "case 3 (other versions) failed"; }
echo "$out" | grep -q "^NOTE: SKIPPED ($version not on crates.io)\$" || { echo "$out"; fail "case 3: not skipped"; }
echo "verify-crates: project without $version: SKIPPED"

# 4. the index cannot be reached: a failure, naming the index (port 1 refuses)
if out="$(LEANTO_CRATES_INDEX="http://127.0.0.1:1/index" run_piece published 2>&1)"; then
  echo "$out"; fail "case 4: an unreachable index did not fail"
fi
echo "$out" | grep -q 'crates.io: http://127.0.0.1:1/index/le/an/leanto-runtime answered HTTP 000' \
  || { echo "$out"; fail "case 4: the failure does not name the index"; }
echo "verify-crates: an unreachable index fails, and names it"

# 5. trusted publishing enabled: a missing version fails, in both shapes
for c in empty other; do
  if out="$(CRATES_TRUSTED_PUBLISHING=enabled run_piece "$c" 2>&1)"; then
    echo "$out"; fail "case 5 ($c, CRATES_TRUSTED_PUBLISHING=enabled): a missing version did not fail"
  fi
  echo "$out" | grep -q 'CRATES_TRUSTED_PUBLISHING=enabled' \
    || { echo "$out"; fail "case 5 ($c): the failure does not name CRATES_TRUSTED_PUBLISHING"; }
done
echo "verify-crates: CRATES_TRUSTED_PUBLISHING=enabled: a missing version fails, not skips"

# 6. the .crate's hash differs from the release's SHA256SUMS
if out="$(run_piece bad 2>&1)"; then
  echo "$out"; fail "case 6 (hash mismatch): the piece installed a .crate SHA256SUMS does not match"
fi
echo "$out" | grep -q 'SHA256SUMS' \
  || { echo "$out"; fail "case 6: the failure does not name SHA256SUMS"; }
echo "verify-crates: a .crate whose hash differs from SHA256SUMS fails, and names it"
echo "verify-crates: bin/verify-release's crates piece: published installs, not-published skips (unless trusted publishing is enabled), a broken index or a hash mismatch fails (stub index, no network)"
