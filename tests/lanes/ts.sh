# Lane ts: the small core's operations and samples in this language, against
# Lean's own answers (Small/ts/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "Small/ts/check.sh"
SMALL_BUILT=1 bash Small/ts/check.sh
