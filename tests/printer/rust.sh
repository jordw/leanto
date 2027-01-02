#!/usr/bin/env bash
# Rust's printer against `syn` (Rust.lean, rust/), in the dev image after `lake build` in dev/:
#   tests/printer/rust.sh [<part>...]     pairs types lexical numbers files bodies random faults; with no part, only build
# PRINTER_BUILT: the checker is built already (several runs at once must not build it).
# PRINTER_SEED and PRINTER_COUNT: which random trees, and how many.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=.lake/printer-rust
if [ -z "${PRINTER_BUILT:-}" ]; then
  mkdir -p $work && cp -r tests/printer/rust/. $work/
  (cd $work && cargo build -q --locked --color never)
fi
# (`lake env` once: several at a time can read each other's half-written files)
leanpath="${PRINTER_LEAN_PATH:-$(cd dev && lake env printenv LEAN_PATH)}"
seed="${PRINTER_SEED:-$((RANDOM * 32768 + RANDOM))}"
count="${PRINTER_COUNT:-20000}"
for part in "$@"; do
  if [ "$part" = bodies ]; then
    (cd dev && PRINTER_BODIES=1 LEAN_PATH="$leanpath" lean ../tests/printer/RustBodies.lean) | $work/target/debug/printer-rust bodies
    continue
  fi
  case $part in
    random) args="random $seed $count"; echo "printer random: PRINTER_SEED=$seed PRINTER_COUNT=$count" ;;
    faults) args="faults ${PRINTER_SEED:-1}"; echo "printer faults: PRINTER_SEED=${PRINTER_SEED:-1}" ;;
    *) args=$part ;;
  esac
  (cd dev && LEAN_PATH="$leanpath" lean --run ../tests/printer/Rust.lean $args) | $work/target/debug/printer-rust "$part"
done
