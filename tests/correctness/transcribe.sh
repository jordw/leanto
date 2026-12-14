#!/usr/bin/env bash
# Correctness/Validate's printed typed transcriptions (proposals/proofs-0.8.md,
# M0) are what `leanto dump-ir --lean` prints today: regenerate each one and
# compare it with the committed file, so a printer change that moves the
# output is a visible diff. The files themselves are compiled by the dev
# package's build (Correctness.+), so a printed definition that Lean rejects
# also fails the build. Also checks that a function the printer must refuse
# is refused, with its reason.
# Run from the repository root, after the dev package is built (the build lane).
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp="$(mktemp -t leanto-transcribe.XXXXXX)"
trap 'rm -f "$tmp"' EXIT
status=0
for pair in Fixtures.Deep:DeepIr Fixtures.Float:FloatIr Fixtures.Numbers:NumbersIr; do
  mod="${pair%%:*}"; file="Correctness/Validate/${pair#*:}.lean"
  (cd dev && lake exe leanto dump-ir --lean "$mod") > "$tmp"
  if ! diff -u "$file" "$tmp" > /dev/null; then
    echo "$file: differs from \`leanto dump-ir --lean $mod\` (regenerate it, review the diff)" >&2
    diff -u "$file" "$tmp" | head -40 >&2 || true
    status=1
  fi
done
# the printer refuses what it cannot transcribe, and says why
if ! grep -q '^-- refused Fixtures.Deep.describe: callee refused: List.getLastD' Correctness/Validate/DeepIr.lean; then
  echo "Correctness/Validate/DeepIr.lean: Fixtures.Deep.describe is not refused for its refused callee List.getLastD" >&2
  status=1
fi
# `dump-ir --plain` is the IR before Machine: no stack primitive, no loop
(cd dev && lake exe leanto dump-ir --plain Fixtures.Deep) > "$tmp"
if grep -q '"stack_new"\|"stack_top"\|"k": "loop"' "$tmp"; then
  echo "dump-ir --plain Fixtures.Deep: the plain IR has Machine's stack or a loop" >&2
  status=1
fi
if [ "$status" = 0 ]; then echo "Correctness/Validate: the printed transcriptions regenerate unchanged"; fi
exit "$status"
