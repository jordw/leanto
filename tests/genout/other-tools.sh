#!/bin/bash
# gofmt and clippy have nothing to say of what gen writes, comments with specs and comparisons of 64 bits included. The options can be
# before and between the languages; one that is none is named; and verify says so where the specs in the comments are what differs.
#   bash tests/genout/other-tools.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/other-tools"; rm -rf "$d"; mkdir -p "$d"
M=tests.fixtures.machine.OtherTools
dev_build $M
says() { grep -qF "$1" "$d/log" || { echo "FAIL: no \"$1\" in:"; cat "$d/log"; exit 1; }; }
LEANTO_KERNEL= leanto gen $M --proofs $M --to go --module other.tools --out "$d/go" --to rs --out "$d/rs" > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
[ -z "$(gofmt -l "$d/go")" ] || { gofmt -d "$d/go"; exit 1; }
grep -rq "//	proved: " "$d/go" || { echo "FAIL: no spec in a comment"; exit 1; }
(cd "$d/rs" && cargo clippy -q --offline --color never -- -D warnings)
if leanto gen $M --to go --out "$d/go" --nope x > "$d/log" 2>&1; then echo "FAIL: --nope"; exit 1; fi
says '`--nope x` is no option of gen, or not for go'
if leanto gen $M --to cobol --out "$d/no" > "$d/log" 2>&1; then echo "FAIL: cobol"; exit 1; fi
says 'the languages are '
if LEANTO_KERNEL= leanto verify $M --to go --module other.tools --out "$d/go" --to rs --out "$d/rs" > "$d/log" 2>&1; then echo "FAIL: verify without --proofs"; exit 1; fi
says 'which `verify` has to be given as `gen` was'
LEANTO_KERNEL= leanto gen $M --to go --module other.tools --out "$d/go" --proofs $M --check > "$d/log" 2>&1 || { cat "$d/log"; exit 1; }
echo "genout other tools: passed"
