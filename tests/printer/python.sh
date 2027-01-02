#!/usr/bin/env bash
# Python's printer against Python's parser (Python.lean, python/check.py), in the dev image after `lake build` in dev/:
#   tests/printer/python.sh <part>...     pairs types files lexical numbers limits samples random refused faults
# PRINTER_SEED and PRINTER_COUNT: which random trees, and how many.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="${PRINTER_LEAN_PATH:-$(cd dev && lake env printenv LEAN_PATH)}"
seed="${PRINTER_SEED:-$((RANDOM * 32768 + RANDOM))}"
count="${PRINTER_COUNT:-20000}"
trees() { (cd dev && LEAN_PATH="$leanpath" lean --run ../tests/printer/Python.lean "$@"); }
check() { python -I tests/printer/python/check.py; }
for part in "$@"; do
  case $part in
    refused) trees refused; continue ;;
    samples) (cd dev && PRINTER_SAMPLES=1 LEAN_PATH="$leanpath" lean ../tests/printer/PythonSamples.lean) | check; continue ;;
    random) args="random $seed $count"; echo "printer random: PRINTER_SEED=$seed PRINTER_COUNT=$count" ;;
    faults) args="faults ${PRINTER_SEED:-1}"; echo "printer faults: PRINTER_SEED=${PRINTER_SEED:-1}" ;;
    *) args=$part ;;
  esac
  trees $args | check
done
