# Lane java: the small core's operations and samples in this language, against
# Lean's own answers (Small/java/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "Small/java/check.sh"
SMALL_BUILT=1 bash Small/java/check.sh
