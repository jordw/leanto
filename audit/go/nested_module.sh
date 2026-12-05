#!/bin/sh
# G16: `--module` could not put the generated packages inside a host's own
# Go module: leanto always wrote a go.mod, so the output was a nested module
# the host's build does not see. Fixed: `--no-go-mod` writes none. Run
# inside the dev image from the repo root.
set -u
h=/tmp/hostmod
rm -rf "$h" && mkdir -p "$h"
printf 'module example.com/app\n\ngo 1.23\n' > "$h/go.mod"
cat > "$h/main.go" <<'GO'
package main

import (
	"fmt"

	"example.com/app/rules/probe/basic"
	"example.com/app/rules/rt"
)

func main() { fmt.Println(basic.AddOne(rt.NatOf(41))) }
GO
(cd "$(dirname "$0")/probe" && /work/.lake/build/bin/leanto gen Probe.Basic --to go --out "$h/rules" --module example.com/app/rules > /dev/null)
ls "$h/rules"
(cd "$h" && GOFLAGS= go build . ; echo "with rules/go.mod, go build exit: $?")
rm -rf "$h/rules"
(cd "$(dirname "$0")/probe" && /work/.lake/build/bin/leanto gen Probe.Basic --to go --out "$h/rules" --module example.com/app/rules --no-go-mod > /dev/null)
ls "$h/rules"
cd "$h" && GOFLAGS= go build . && echo "--no-go-mod: $(./app)"
