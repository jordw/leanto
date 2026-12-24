#!/bin/bash
# What a caller passes that isn't one of the argument's values is refused, whatever the type (tests/fixtures/machine/Refuses.lean): in
# TypeScript, and in Go what its compiler lets through.
#   bash tests/genout/refuses.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/refuses"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.Refuses
dev_build $M
leanto gen $M --to ts --out "$d/ts" --to go --out "$d/go" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
cp tests/genout/refuses.mts "$d/"; echo '{"type":"module"}' > "$d/package.json"
node "$d/refuses.mts"
mkdir "$d/go/try"; cp tests/genout/refuses.go "$d/go/try/main.go"
(cd "$d/go" && gofmt -l . | { ! grep .; } && go vet ./... && go run ./try)
echo "genout refuses: passed"
