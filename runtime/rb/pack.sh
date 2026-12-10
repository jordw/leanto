#!/bin/sh
# Build the RubyGems package leanto-runtime (runtime/rb/leanto-runtime.gemspec)
# into <out-dir>: leanto-runtime-<v>.gem. Prints its path, and nothing else
# on stdout. Runs in the dev container, which has gem: `sh runtime/rb/pack.sh
# <out-dir>`. bin/release calls it there, and the release workflow publishes
# what it writes to RubyGems by Trusted Publishing (docs/releasing.md).
# Nothing is written to runtime/rb: the gem is built in a fresh temporary
# directory (a copy of the gemspec, lib/, sig/, README.md and the repo's
# LICENSE), so a stray .gem in the tree can never be packed by mistake.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
stage="$(mktemp -d "${TMPDIR:-/tmp}/leanto-gem.XXXXXX")"
trap 'rm -rf "$stage"' EXIT INT TERM

src="$stage/src"
mkdir -p "$src"
cp -r "$here/lib" "$here/sig" "$here/leanto-runtime.gemspec" "$here/README.md" "$here/../../LICENSE" "$src/"
(cd "$src" && gem build leanto-runtime.gemspec) >&2

n="$(ls "$src"/*.gem | wc -l | tr -d ' ')"
if [ "$n" != 1 ]; then
  echo "runtime/rb/pack.sh: the build wrote $n gems, expected 1" >&2
  exit 1
fi
cp "$src"/*.gem "$out/"
gem_file="$(basename "$src"/*.gem)"
echo "$out/$gem_file"
