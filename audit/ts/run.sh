#!/bin/sh
# Build the probe project and regenerate its TypeScript inside the dev image.
#   audit/ts/run.sh            against this checkout (main)  -> probe/out/ts
#   audit/ts/run.sh merged DIR against a checkout DIR of main with rw/happy-seal,
#                              rw/rustic-crow and rw/brisk-crane merged (its
#                              leanto built: `lake build` there)  -> probe/out-merged/ts
# Expected results: probe/expected/<Module>.jsonl (written by the #evals).
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
sum="$(find "$root/docker" -type f | LC_ALL=C sort | xargs cat | cksum | cut -d' ' -f1)"
image="${LEANTO_DEV_IMAGE:-leanto-dev:$sum}"
out=out
if [ "${1:-}" = merged ]; then
  dir="$(cd "$2" && pwd)"
  mkdir -p "$dir/audit/ts/probe"
  cp -r "$here/probe/Probe" "$here/probe/Probe.lean" "$here/probe/lakefile.toml" "$here/probe/lake-manifest.json" "$here/probe/lean-toolchain" "$dir/audit/ts/probe/"
  # Probe.Perf uses string positions (rw/rustic-crow): merged tree only
  echo 'import Probe.Perf' >> "$dir/audit/ts/probe/Probe.lean"
  root="$dir"; out=out-merged
fi
docker run --rm --user "$(id -u):$(id -g)" -e HOME=/tmp -v "$root":/work -w /work/audit/ts/probe \
  -v leanto-elan-toolchains:/elan/toolchains "$image" sh -c "lake build 2>&1 | grep -v '^✔\|^ℹ \[\|^⣿\|Build completed' ; rm -rf out/ts && lake exe leanto gen Probe --to ts --out /work/audit/ts/probe/out/ts > /dev/null"
if [ "$out" = out-merged ]; then
  rm -rf "$here/probe/out-merged" && mkdir -p "$here/probe/out-merged" && cp -r "$root/audit/ts/probe/out/ts" "$here/probe/out-merged/"
  mkdir -p "$here/probe/expected" && cp "$root/audit/ts/probe/expected/"*.jsonl "$here/probe/expected/"
fi
