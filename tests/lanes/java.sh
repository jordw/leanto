# Lane java: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/java/check.sh), on what lane build generated; and
# the Java printer against javac's parser (tests/printer/java.sh).
. tests/lanes/lib.sh
step "Java: the samples, and the printer"
export PRINTER_LEAN_PATH="$(cd dev && lake env printenv LEAN_PATH)"
side_by_side <<'STEPS'
tests/fixtures/small/java/check.sh | SMALL_BUILT=1 bash tests/fixtures/small/java/check.sh
the printer: every pair, types, boundaries, numbers, files, what is refused | bash tests/printer/java.sh pairs types lexical numbers files refused
the printer: random trees | bash tests/printer/java.sh random
the printer with a fault in it | bash tests/printer/java.sh faults
STEPS
