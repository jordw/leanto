#!/bin/sh
# Build the probe project and regenerate its TypeScript inside the dev image.
#   audit/ts/run.sh [--ts-imports ts|bare|js]   (from the repo root or anywhere)
# Output: audit/ts/probe/out/ts. Then run audit/ts/check.sh for the repros.
set -eu
root="$(cd "$(dirname "$0")/../.." && pwd)"
sum="$(find "$root/docker" -type f | LC_ALL=C sort | xargs cat | cksum | cut -d' ' -f1)"
image="${LEANTO_DEV_IMAGE:-leanto-dev:$sum}"
exec docker run --rm --user "$(id -u):$(id -g)" -e HOME=/tmp -v "$root":/work -w /work/audit/ts/probe \
  -v leanto-elan-toolchains:/elan/toolchains "$image" sh -c "lake build 2>&1 | grep -v '^✔\|^ℹ \[\|^⣿\|Build completed' ; rm -rf out/ts && lake exe leanto gen Probe --to ts --out /work/audit/ts/probe/out/ts $* > /dev/null"
