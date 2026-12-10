# Lane ir: the Lean-computed vectors through the Core IR evaluator
# (proposals/ir-eval.md; tests/ir/Eval.lean). Every replayed case
# (tests/vectors/replay.json, Lean's own results) and every named case
# (tests/vectors/cases.json, `Fixtures.Cases.run which arg`) whose function
# the evaluator runs must give Lean's string: a disagreement, a fault the IR must
# not produce, or a missing Lean result fails the lane. A construct the
# evaluator refuses, and a case text the checker does not read, are counted
# and named in the log, not failures. The lane takes about 15 seconds (most
# of it lowering the Fixtures in-process, as dump-ir does).
. tests/lanes/lib.sh
step "the replayed cases through the Core IR evaluator (leanto-ir-eval)"
(cd /work/dev && lake exe leanto-ir-eval /work/tests/vectors/replay.json /work/tests/vectors/cases.json)
