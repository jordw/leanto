# Lane rb: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/rb/check.sh), on what lane build generated; and
# the Ruby printer against Ruby's parser (tests/printer/ruby.sh).
. tests/lanes/lib.sh
step "Ruby: the samples, and the printer"
export PRINTER_LEAN_PATH="$(cd dev && lake env printenv LEAN_PATH)"
side_by_side <<'STEPS'
tests/fixtures/small/rb/check.sh | SMALL_BUILT=1 bash tests/fixtures/small/rb/check.sh
the printer: every pair, boundaries, numbers, files, limits, the samples' files, what is refused | bash tests/printer/ruby.sh pairs lexical numbers files limits samples refused
the printer: random trees | bash tests/printer/ruby.sh random
the printer with a fault in it | bash tests/printer/ruby.sh faults
STEPS
