# Lane fixtures: tests/fixtures/small/Fixtures generated in all six languages, two modules into
# one directory, and compiled (tests/fixtures/small/fixtures.sh).
. tests/lanes/lib.sh
step "tests/fixtures/small/fixtures.sh"
bash tests/fixtures/small/fixtures.sh "$S/fixtures"
