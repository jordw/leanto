#!/usr/bin/env bash
# Java's printer against javac's parser (Java.lean, java/Check.java), in the dev image after `lake build` in dev/:
#   tests/printer/java.sh <part>...       pairs types files lexical numbers random refused faults
# PRINTER_SEED and PRINTER_COUNT: which random trees, and how many.
set -euo pipefail
cd "$(dirname "$0")/../.."
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="${PRINTER_LEAN_PATH:-$(cd dev && lake env printenv LEAN_PATH)}"
seed="${PRINTER_SEED:-$((RANDOM * 32768 + RANDOM))}"
count="${PRINTER_COUNT:-20000}"
classes="$(mktemp -d)"
trap 'rm -rf "$classes"' EXIT
javac -d "$classes" tests/fixtures/small/java/Json.java tests/printer/java/Check.java
trees() { (cd dev && LEAN_PATH="$leanpath" lean --run ../tests/printer/Java.lean "$@"); }
for part in "$@"; do
  case $part in
    refused) trees refused; continue ;;
    random) args="random $seed $count"; echo "printer random: PRINTER_SEED=$seed PRINTER_COUNT=$count" ;;
    faults) args="faults ${PRINTER_SEED:-1}"; echo "printer faults: PRINTER_SEED=${PRINTER_SEED:-1}" ;;
    *) args=$part ;;
  esac
  trees $args | java -cp "$classes" Check "$part"
done
