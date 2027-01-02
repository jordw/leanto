# Lane go: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/go/check.sh), on what lane build generated; and
# the Go printer against Go's parser (tests/printer/go.sh).
. tests/lanes/lib.sh
step "Go: the samples, and the printer"
export PRINTER_LEAN_PATH="$(cd dev && lake env printenv LEAN_PATH)"
side_by_side <<'STEPS'
tests/fixtures/small/go/check.sh | SMALL_BUILT=1 bash tests/fixtures/small/go/check.sh
the printer: every pair, types, boundaries, numbers, files, what is refused | bash tests/printer/go.sh pairs types lexical numbers files refused
the printer: random trees | bash tests/printer/go.sh random
the printer with a fault in it | bash tests/printer/go.sh faults
STEPS
