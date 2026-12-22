#!/usr/bin/env bash
# The decomposition behind the liveness checks (LiveGraph.decompose):
#   bash tests/machine/decompose.sh
# tests/machine/Decompose.lean compares it with the plain way to write it on
# random graphs, and bounds its memory on a large one.
set -euo pipefail
. tests/lanes/lib.sh
dev_build Leanto
(cd dev && lake env lean ../tests/machine/Decompose.lean)
echo "ok: LiveGraph.decompose"
