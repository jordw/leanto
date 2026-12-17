# Lane rb: the small core's operations and samples in this language, against
# Lean's own answers (Small/rb/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "Small/rb/check.sh"
SMALL_BUILT=1 bash Small/rb/check.sh
