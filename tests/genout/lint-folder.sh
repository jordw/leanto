#!/usr/bin/env bash
# Modules of one folder, linted together: each translates as it does by itself, though two of them have a type of one name.
#   bash tests/genout/lint-folder.sh <scratch>   (lane genout)
set -euo pipefail
. tests/lanes/lib.sh
d="$1/lint-folder"; rm -rf "$d"; mkdir -p "$d"
dev_build Examples.Cart Examples.Consent
leanto lint Examples.Cart Examples.Consent --to ts > "$d/log" 2>&1 || { echo "FAIL: lint of two modules of a folder"; cat "$d/log"; exit 1; }
for m in Cart Consent; do
  leanto lint Examples.$m --to ts > "$d/one" 2>&1
  grep -qxF "$(grep "^Examples.$m:" "$d/one")" "$d/log" || { echo "FAIL: $m isn't as it is by itself"; cat "$d/one" "$d/log"; exit 1; }
done
echo "genout lint of a folder's modules: passed"
