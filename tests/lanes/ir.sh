# Lane ir: the Lean-computed vectors through the Core IR evaluator
# (proposals/ir-eval.md; tests/ir/Eval.lean). Every replayed case
# (tests/vectors/replay.json, Lean's own results) and every named case
# (tests/vectors/cases.json, `Fixtures.Cases.run which arg`) whose function
# the evaluator runs must give Lean's string: a disagreement, a fault the IR must
# not produce, or a missing Lean result fails the lane. A construct the
# evaluator refuses, and a case text the checker does not read, are counted
# and named in the log, not failures. The lane takes about 15 seconds (most
# of it lowering the Fixtures in-process, as dump-ir does). It passes
# --arg-limit=1000, which skips the 18 deep/rec named cases whose plain-number
# argument exceeds 1000 (20,000-1,000,000 deep: minutes interpreted, isort at
# 20,000 being quadratic); without the flag the same command runs them too
# (about two minutes). A wrong-arity primitive call is a failed fault, not a
# refusal, so it fails here too.
. tests/lanes/lib.sh
need_file tests/vectors/replay.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
need_file tests/vectors/cases.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
step "the replayed cases through the Core IR evaluator (leanto-ir-eval)"
(cd /work/dev && lake exe leanto-ir-eval --arg-limit=1000 /work/tests/vectors/replay.json /work/tests/vectors/cases.json)
