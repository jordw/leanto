# Lane rs: the small core's operations and samples in this language, against
# Lean's own answers (Small/rust/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "Small/rust/check.sh"
SMALL_BUILT=1 bash Small/rust/check.sh
