#!/bin/sh
# Build the npm package @leanto/runtime (runtime/ts/package.json) into
# <out-dir>/leanto-runtime-<version>.tgz and print its path. Runs in the dev
# container (tsc, npm), from anywhere: `sh runtime/ts/pack.sh <out-dir>`.
# bin/release and bin/test (tests/npm) call it. Nothing is written to
# runtime/ts: the package is built in a copy, under <out-dir>/stage.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
stage="$out/stage"
rm -rf "$stage" && mkdir -p "$stage"
cp "$here/runtime.ts" "$here/package.json" "$here/tsconfig.json" "$here/README.md" "$here/../../LICENSE" "$stage/"
tsc -p "$stage/tsconfig.json"
# npm pack writes no timestamps of its own (every entry is dated 1985), so
# the tarball depends only on the files
(cd "$stage" && npm pack --silent --pack-destination "$out" > "$out/.packed") >&2
echo "$out/$(cat "$out/.packed")"
rm -rf "$stage" "$out/.packed"
