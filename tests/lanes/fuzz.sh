# Lane fuzz: differential fuzzing with a fixed seed (tests/fuzz/README.md;
# bin/fuzz for more): inputs Lean generates and evaluates, run through every
# language's generated code; known open bugs are in tests/fuzz/expected.tsv.
. tests/lanes/lib.sh
step "differential fuzzing, fixed seed"
python tests/fuzz/fuzz.py --seed 1 --count 480 --out "$S/fuzz"
