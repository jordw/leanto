# Lane fuzz: differential fuzzing with a fixed seed (tests/fuzz/README.md;
# bin/fuzz for more): inputs Lean generates and evaluates, run through every
# language's generated code; known open bugs are in tests/fuzz/expected.tsv.
# A case that gets no result within --case-timeout seconds (default 30) is
# reported as a hang (language, case id, seed, repro) and fails the lane.
. tests/lanes/lib.sh
step "the fuzz harness's hang watchdog (tests/fuzz/watchdog_test.py)"
python tests/fuzz/watchdog_test.py
step "differential fuzzing, fixed seed"
python tests/fuzz/fuzz.py --seed 1 --count 480 --out "$S/fuzz"
