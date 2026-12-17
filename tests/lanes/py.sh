# Lane py: the small core's operations and samples in this language, against
# Lean's own answers (Small/py/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "Small/py/check.sh"
SMALL_BUILT=1 bash Small/py/check.sh
