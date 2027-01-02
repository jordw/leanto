#!/usr/bin/env bash
# Ruby's printer against Prism (Ruby.lean, ruby/check.rb), in the dev image after `lake build` in dev/:
#   tests/printer/ruby.sh <part>...     pairs files lexical numbers limits samples random refused faults
# PRINTER_SEED and PRINTER_COUNT: which random trees, and how many.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="${PRINTER_LEAN_PATH:-$(cd dev && lake env printenv LEAN_PATH)}"
seed="${PRINTER_SEED:-$((RANDOM * 32768 + RANDOM))}"
count="${PRINTER_COUNT:-20000}"
trees() { (cd dev && LEAN_PATH="$leanpath" lean --run ../tests/printer/Ruby.lean "$@"); }
# (Ruby's compiler can loop, and nothing else in the process runs while it does)
check() { timeout -s KILL 900 ruby tests/printer/ruby/check.rb; }
for part in "$@"; do
  case $part in
    refused) trees refused; continue ;;
    samples) (cd dev && PRINTER_SAMPLES=1 LEAN_PATH="$leanpath" lean ../tests/printer/RubySamples.lean) | check; continue ;;
    random) args="random $seed $count"; echo "printer random: PRINTER_SEED=$seed PRINTER_COUNT=$count" ;;
    faults) args="faults ${PRINTER_SEED:-1}"; echo "printer faults: PRINTER_SEED=${PRINTER_SEED:-1}" ;;
    *) args=$part ;;
  esac
  trees $args | check
done
