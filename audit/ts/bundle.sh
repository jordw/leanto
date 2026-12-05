#!/bin/sh
# Finding 16: what a bundler keeps when an app imports one generated function.
# Needs network once (npm installs esbuild 0.24.2 into a scratch directory).
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
tmp="${TMPDIR:-/tmp}/leanto-audit-bundle"
mkdir -p "$tmp" && cd "$tmp"
[ -x node_modules/.bin/esbuild ] || npm install --no-audit --no-fund esbuild@0.24.2 >/dev/null
for d in out out-merged; do
  printf 'import { dec } from "%s/probe/%s/ts/Probe/Host.ts";\nconsole.log(dec(5n));\n' "$here" "$d" > entry-$d.ts
  ./node_modules/.bin/esbuild entry-$d.ts --bundle --format=esm --tree-shaking=true --outfile=b-$d.js --log-level=warning
  echo "$d: $(wc -c < b-$d.js) bytes for one natSub; kept:"; grep -o "var [A-Za-z0-9]* = class\|new [a-zA-Z0-9.]*TextEncoder()\|function keyOf" b-$d.js | sort -u | sed 's/^/  /'
done
