# Lane py: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/py/check.sh), on what lane build generated; and
# the Python printer against Python's parser (tests/printer/python.sh).
. tests/lanes/lib.sh
step "Python: the samples, and the printer"
export PRINTER_LEAN_PATH="$(cd dev && lake env printenv LEAN_PATH)"
side_by_side <<'STEPS'
tests/fixtures/small/py/check.sh | SMALL_BUILT=1 bash tests/fixtures/small/py/check.sh
the printer: every pair, types, boundaries, numbers, files, limits, the samples' files, what is refused | bash tests/printer/python.sh pairs types lexical numbers files limits samples refused
the printer: random trees | bash tests/printer/python.sh random
the printer with a fault in it | bash tests/printer/python.sh faults
STEPS
