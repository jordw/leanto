#!/usr/bin/env bash
# TypeScript's printer against TypeScript's parser (TS.lean, ts/check.mts), in the dev image after `lake build` in dev/:
#   tests/printer/ts.sh <part>...       pairs types files lexical numbers random faults
# PRINTER_SEED and PRINTER_COUNT: which random trees, and how many.
set -euo pipefail
cd "$(dirname "$0")/../.."
typescript="$(npm root -g)/typescript"
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="${PRINTER_LEAN_PATH:-$(cd dev && lake env printenv LEAN_PATH)}"
seed="${PRINTER_SEED:-$((RANDOM * 32768 + RANDOM))}"
count="${PRINTER_COUNT:-40000}"
for part in "$@"; do
  case $part in
    random) args="random $seed $count"; echo "printer random: PRINTER_SEED=$seed PRINTER_COUNT=$count" ;;
    faults) args="faults ${PRINTER_SEED:-1}"; echo "printer faults: PRINTER_SEED=${PRINTER_SEED:-1}" ;;
    *) args=$part ;;
  esac
  (cd dev && LEAN_PATH="$leanpath" lean --run ../tests/printer/TS.lean $args) | node tests/printer/ts/check.mts "$typescript" "$part"
done
