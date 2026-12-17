# Lane go: the small core's operations and samples in this language, against
# Lean's own answers (Small/go/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "Small/go/check.sh"
SMALL_BUILT=1 bash Small/go/check.sh
