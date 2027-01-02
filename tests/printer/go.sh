#!/usr/bin/env bash
# Go's printer against Go's parser (Go.lean, go/check.go), in the dev image after `lake build` in dev/:
#   tests/printer/go.sh <part>...       pairs types files lexical numbers random refused faults
# PRINTER_SEED and PRINTER_COUNT: which random trees, and how many.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="${PRINTER_LEAN_PATH:-$(cd dev && lake env printenv LEAN_PATH)}"
seed="${PRINTER_SEED:-$((RANDOM * 32768 + RANDOM))}"
count="${PRINTER_COUNT:-20000}"
trees() { (cd dev && LEAN_PATH="$leanpath" lean --run ../tests/printer/Go.lean "$@"); }
for part in "$@"; do
  case $part in
    refused) trees refused; continue ;;
    random) args="random $seed $count"; echo "printer random: PRINTER_SEED=$seed PRINTER_COUNT=$count" ;;
    faults) args="faults ${PRINTER_SEED:-1}"; echo "printer faults: PRINTER_SEED=${PRINTER_SEED:-1}" ;;
    *) args=$part ;;
  esac
  trees $args | (cd tests/printer/go && go run check.go)
done
