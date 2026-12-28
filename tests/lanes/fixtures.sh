# Lane fixtures: tests/fixtures/small/Fixtures generated in all six languages, two modules into
# one directory, and compiled (tests/fixtures/small/fixtures.sh).
. tests/lanes/lib.sh
step "tests/fixtures/small/fixtures.sh"
bash tests/fixtures/small/fixtures.sh "$S/fixtures"
step "projects of three models: what is written compiles, and says what Lean says (tests/projects/run.sh cases)"
bash tests/projects/run.sh cases "$S/projects"
