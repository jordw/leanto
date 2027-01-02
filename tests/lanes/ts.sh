# Lane ts: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/ts/check.sh), on what lane build generated; and
# the TypeScript printer against TypeScript's parser (tests/printer/ts.sh).
. tests/lanes/lib.sh
step "TypeScript: the samples, and the printer"
export PRINTER_LEAN_PATH="$(cd dev && lake env printenv LEAN_PATH)"
side_by_side <<'EOF'
tests/fixtures/small/ts/check.sh | SMALL_BUILT=1 bash tests/fixtures/small/ts/check.sh
the printer: every pair, the boundaries, numbers | bash tests/printer/ts.sh pairs lexical numbers
the printer: whole files, and rt.ts | bash tests/printer/ts.sh files
the printer: comparisons that could be types | bash tests/printer/ts.sh types
the printer: random trees | bash tests/printer/ts.sh random
the printer with a fault in it | bash tests/printer/ts.sh faults
EOF
