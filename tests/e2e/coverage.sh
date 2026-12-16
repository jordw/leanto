#!/usr/bin/env bash
# Proved end to end (docs/end-to-end.md, "Measuring it fast"): per language, how
# many exported functions of Fixtures, and of each module of Examples/, are
# proved end to end (with no hypothesis, and under the transcription
# hypothesis), and for the rest the first link of the chain that fails.
# A measurement, not a pass/fail check: run by hand, from the repository root,
# after the dev package is built (`bin/dev --dev lake build`):
#   bin/dev bash tests/e2e/coverage.sh [--lang rs,go] [-j N] [--raw FILE] [<Module>]
# `tests/e2e/coverage.sh --help` has the options. The modules run in parallel,
# and link 1's verdict of a function nothing it depends on has changed is read
# from a cache (Leanto/E2eCache.lean), so a rerun proves only what changed;
# `--no-cache` proves everything, as the script did before it.
set -euo pipefail
cd "$(dirname "$0")/../.."
py="$(command -v python3 || command -v python)"
exec "$py" tests/e2e/coverage.py "$@"
