# Lane rs: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/rust/check.sh), on what lane build generated.
. tests/lanes/lib.sh
step "tests/fixtures/small/rust/check.sh"
SMALL_BUILT=1 bash tests/fixtures/small/rust/check.sh
