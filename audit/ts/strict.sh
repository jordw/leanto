#!/bin/sh
# tsc with the strictest settings (tsconfig.strictest.json) over main's and the
# merged tree's generated probes, and declaration emit with isolatedDeclarations
# (tsconfig.decl.json), in the dev image.
cd "$(dirname "$0")"
root="$(cd ../.. && pwd)"
sum="$(find "$root/docker" -type f | LC_ALL=C sort | xargs cat | cksum | cut -d' ' -f1)"
for d in out out-merged; do
  echo "== tsc strictest over probe/$d"
  ln -sfn "$d" probe/cur
  docker run --rm --user "$(id -u):$(id -g)" -v "$root":/work -w /work/audit/ts "leanto-dev:$sum" tsc -p tsconfig.strictest.json
done
echo "== declaration emit (isolatedDeclarations) over probe/out-merged"
docker run --rm --user "$(id -u):$(id -g)" -v "$root":/work -w /work/audit/ts "leanto-dev:$sum" tsc -p tsconfig.decl.json
