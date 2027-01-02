# Lane rs: the small core's operations and samples in this language, against
# Lean's own answers (tests/fixtures/small/rust/check.sh), on what lane build generated; and
# the Rust printer against `syn` (tests/printer/rust.sh).
. tests/lanes/lib.sh
step "Rust: the samples, and the printer"
export PRINTER_LEAN_PATH="$(cd dev && lake env printenv LEAN_PATH)"
bash tests/printer/rust.sh
export PRINTER_BUILT=1
side_by_side <<'EOF'
tests/fixtures/small/rust/check.sh | SMALL_BUILT=1 bash tests/fixtures/small/rust/check.sh
the printer: every pair, types, boundaries, numbers, files | bash tests/printer/rust.sh pairs types lexical numbers files
the printer: the samples' functions, and with one thing changed | bash tests/printer/rust.sh bodies
the printer: random trees | bash tests/printer/rust.sh random
the printer with a fault in it | bash tests/printer/rust.sh faults
EOF
