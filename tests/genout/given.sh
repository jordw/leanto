#!/bin/bash
# What a generated function gave is passed back without being looked at again, in TypeScript, and in Go a map that was looked at once;
# what a host made of it is looked at, and nothing of that is to be seen on the values, but that in TypeScript they are frozen.
#   bash tests/genout/given.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/given"; rm -rf "$d"; mkdir -p "$d"
dev_build Examples.ORSet tests.fixtures.machine.Refuses tests.fixtures.machine.Given
leanto gen Examples.ORSet --to ts --out "$d/ts" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
cp tests/genout/given.mts "$d/"; echo '{"type":"module"}' > "$d/package.json"
node "$d/given.mts"
leanto gen tests.fixtures.machine.Given --to ts --out "$d/parts" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
cp tests/genout/given-parts.mts "$d/"; node "$d/given-parts.mts"
leanto gen tests.fixtures.machine.Refuses --to go --out "$d/go" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
mkdir "$d/go/try"; cp tests/genout/given.go "$d/go/try/main.go"
(cd "$d/go" && gofmt -l . | { ! grep .; } && go vet ./... && go run ./try)
echo "genout given values: passed"
