#!/usr/bin/env bash
# bin/verify-release's rubygems piece (lang rb's second install, from
# RubyGems once leanto-runtime <version> is published), run against a local
# stub of rubygems.org's versions API instead of the real one:
# `bash verify-rubygems.sh <scratch dir>`, by lane runtimes (no network;
# 127.0.0.1 is local). The piece itself is not copied here: its helpers and
# rubygems_piece are taken out of bin/verify-release, so the test runs the
# code the release check runs.
#   1. an API listing this version (with the release gem's sha256): the piece
#      downloads the gem, checks it against the release's SHA256SUMS,
#      installs it into a clean GEM_HOME, and prints the version
#   2. no project (404): the piece is SKIPPED, and says so
#   3. a project with other versions: SKIPPED, likewise
#   4. an API that cannot be reached: the piece fails, and names it
#   5. RUBYGEMS_TRUSTED_PUBLISHING=enabled with cases 2 and 3: the piece
#      FAILS (once trusted publishing is on, a missing version is a broken
#      release, not a skip)
#   6. a gem file whose hash differs from the release's SHA256SUMS: the
#      piece fails, and names SHA256SUMS (the gem on RubyGems is checked
#      against the release's checksums before anything is installed)
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/verify-rubygems" && cd "$1/verify-rubygems" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
[ -n "$version" ] || { echo "verify-rubygems: no version in lakefile.toml"; exit 1; }

# the piece's code: the helpers it uses (begin to the line before the
# per-language functions), die, and the rubygems block
block="$d/piece.sh"
{ grep '^die() {' "$root/bin/verify-release"
  sed -n '/^begin() {/,/^# --- one function per language/p' "$root/bin/verify-release" | sed '$d'
  sed -n '/^# BEGIN rubygems/,/^# END rubygems/p' "$root/bin/verify-release"; } > "$block"
grep -q '^rubygems_piece() {' "$block" || { echo "verify-rubygems: bin/verify-release has no rubygems_piece"; exit 1; }

# a gem, as the release has it
sh "$root/runtime/rb/pack.sh" "$d/dist" > /dev/null
gem_file="leanto-runtime-$version.gem"
[ -f "$d/dist/$gem_file" ] || { echo "verify-rubygems: no $gem_file"; exit 1; }
mkdir -p "$d/dl"
(cd "$d/dist" && sha256sum "$gem_file") > "$d/dl/SHA256SUMS"
good_sha="$(awk '{ print $1 }' "$d/dl/SHA256SUMS")"

# a stub API per case: <case>/api/v1/versions/leanto-runtime.json and
# <case>/gems/<gem>, as rubygems.org serves them
idx="$d/index"
for c in published other bad empty; do
  mkdir -p "$idx/$c/api/v1/versions" "$idx/$c/gems"
done
cp "$d/dist/$gem_file" "$idx/published/gems/"
cp "$d/dist/$gem_file" "$idx/bad/gems/"
printf 'x' >> "$idx/bad/gems/$gem_file"
port="$(ruby -rsocket -e 's = TCPServer.new("127.0.0.1", 0); puts s.addr[1]; s.close')"
IDX="$idx" ruby - "$version" "$good_sha" "$port" "$gem_file" <<'RB'
require "json"
version, sha, port, gem_file = ARGV
dir = ENV.fetch("IDX")
{
  "published" => [{ "number" => version, "sha" => sha }],
  "other" => [{ "number" => "0.0.1", "sha" => "0" * 64 }],
  "bad" => [{ "number" => version, "sha" => sha }],
}.each do |c, entries|
  list = entries.map do |e|
    { "number" => e["number"], "platform" => "ruby", "sha" => e["sha"],
      "gem_uri" => "http://127.0.0.1:#{port}/#{c}/gems/#{gem_file}" }
  end
  File.write("#{dir}/#{c}/api/v1/versions/leanto-runtime.json", JSON.generate(list))
end
RB

python -m http.server "$port" --bind 127.0.0.1 --directory "$idx" > "$d/http.log" 2>&1 &
srv=$!
trap 'kill $srv 2>/dev/null || true' EXIT INT TERM
i=0
until curl -fsS -o /dev/null "http://127.0.0.1:$port/published/gems/$gem_file" 2>/dev/null; do
  i=$((i + 1)); [ "$i" -lt 100 ] || { echo "verify-rubygems: the stub API did not start"; cat "$d/http.log"; exit 1; }
  sleep 0.1
done
base="http://127.0.0.1:$port"

# run_piece <api base>: the piece against that API, in a subshell as the
# release check runs it (die exits). Sets the outputs the cases read.
run_piece() {
  (
    set -euo pipefail
    d="$d"; version="$version"
    STEPF="$d/step"; PIECEF="$d/pieces"; : > "$PIECEF"
    . "$block"
    LEANTO_RUBYGEMS_API="$1"
    rubygems_piece
    echo "NOTE: $rubygems_note"
    [ ! -s "$PIECEF" ] || echo "SKIP: $(cat "$PIECEF")"
  )
}

fail() { echo "verify-rubygems: $*" >&2; exit 1; }

# 1. published: installed from the stub API's gem, and printed
out="$(run_piece "$base/published/api/v1" 2>&1)" || { echo "$out"; fail "case 1 (published) failed"; }
echo "$out" | grep -q "^NOTE: $version from RubyGems (leanto-runtime $version)\$" \
  || { echo "$out"; fail "case 1: the piece did not install and print $version"; }
echo "$out" | grep -q '^SKIP:' && { echo "$out"; fail "case 1 skipped an install"; }
echo "verify-rubygems: published: installed $version from the gem RubyGems lists, and imported it"

# 2. the project is not on the stub
out="$(run_piece "$base/empty/api/v1" 2>&1)" || { echo "$out"; fail "case 2 (not on RubyGems) failed"; }
echo "$out" | grep -q '^NOTE: SKIPPED (not on RubyGems)$' || { echo "$out"; fail "case 2: not skipped"; }
echo "$out" | grep -q "^SKIP: rubygems: SKIPPED, leanto-runtime is not on RubyGems\$" \
  || { echo "$out"; fail "case 2: the skip is not said in the piece's list"; }
echo "verify-rubygems: not on RubyGems: SKIPPED, and said so"

# 3. the project is there, without this version
out="$(run_piece "$base/other/api/v1" 2>&1)" || { echo "$out"; fail "case 3 (other versions) failed"; }
echo "$out" | grep -q "^NOTE: SKIPPED ($version not on RubyGems)\$" || { echo "$out"; fail "case 3: not skipped"; }
echo "verify-rubygems: project without $version: SKIPPED"

# 4. the API cannot be reached: a failure, naming it (port 1 refuses)
if out="$(run_piece "http://127.0.0.1:1/api/v1" 2>&1)"; then
  echo "$out"; fail "case 4: an unreachable API did not fail"
fi
echo "$out" | grep -q 'RubyGems: http://127.0.0.1:1/api/v1/versions/leanto-runtime.json answered HTTP 000' \
  || { echo "$out"; fail "case 4: the failure does not name the API"; }
echo "verify-rubygems: an unreachable API fails, and names it"

# 5. trusted publishing enabled: a missing version fails, in both shapes
for api in "$base/empty/api/v1" "$base/other/api/v1"; do
  if out="$(RUBYGEMS_TRUSTED_PUBLISHING=enabled run_piece "$api" 2>&1)"; then
    echo "$out"; fail "case 5 ($api, RUBYGEMS_TRUSTED_PUBLISHING=enabled): a missing version did not fail"
  fi
  echo "$out" | grep -q 'RUBYGEMS_TRUSTED_PUBLISHING=enabled' \
    || { echo "$out"; fail "case 5 ($api): the failure does not name RUBYGEMS_TRUSTED_PUBLISHING"; }
done
echo "verify-rubygems: RUBYGEMS_TRUSTED_PUBLISHING=enabled: a missing version fails, not skips"

# 6. the gem file's hash differs from the release's SHA256SUMS
if out="$(run_piece "$base/bad/api/v1" 2>&1)"; then
  echo "$out"; fail "case 6 (hash mismatch): the piece installed a gem SHA256SUMS does not match"
fi
echo "$out" | grep -q 'SHA256SUMS' \
  || { echo "$out"; fail "case 6: the failure does not name SHA256SUMS"; }
echo "verify-rubygems: a gem whose hash differs from SHA256SUMS fails, and names it"
echo "verify-rubygems: bin/verify-release's rubygems piece: published installs, not-published skips (unless trusted publishing is enabled), a broken API or a hash mismatch fails (stub API, no network)"
