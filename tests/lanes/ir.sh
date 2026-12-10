# Lane ir: the Lean-computed vectors through the Core IR evaluator
# (proposals/ir-eval.md; tests/ir/Eval.lean). Every replayed case
# (tests/vectors/replay.json, Lean's own results) and every named case
# (tests/vectors/cases.json, `Fixtures.Cases.run which arg`) must give
# Lean's string through the evaluator: a disagreement, a fault the IR must
# not produce, a missing Lean result, a refused case (a construct or
# primitive the evaluator has no faithful meaning for), a not-read case
# (a case text the checker's reader does not elaborate), or a primitive the
# fixture IR uses but the evaluator does not evaluate, fails the lane
# (exit 1 from leanto-ir-eval). The clean run has 0 refused and 0 not read,
# so no allow-list is needed; if a legitimate refusal ever appears, it
# belongs in an explicit allow-list with a reason, not in a silent pass.
# The lane takes about 15 seconds (most of it lowering the Fixtures
# in-process, as dump-ir does). It passes --arg-limit=1000, which skips the
# 18 deep/rec named cases whose plain-number argument exceeds 1000
# (20,000-1,000,000 deep: minutes interpreted, isort at 20,000 being
# quadratic); the skipped count is printed. Under `bin/test --full` (and so
# in slow.yml's nightly lane jobs) the flag is omitted and those 18 run
# too (about two minutes): running them nightly rather than making the
# evaluator's list environment (Leanto/IR/Eval.lean) fast enough to drop
# the limit, because scoped trimming by length, assign-first-binding and
# closure `env ++ bound` all depend on that list shape, and the cost is
# paid only by the full run. A wrong-arity primitive call is a failed
# fault, not a refusal, so it fails here too.
. tests/lanes/lib.sh
need_file tests/vectors/replay.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
need_file tests/vectors/cases.json "the build lane's vector runs in gen_run (tests/lanes/gen.sh; bin/gen core)"
step "the replayed cases through the Core IR evaluator (leanto-ir-eval)"
if $full; then
  (cd /work/dev && lake exe leanto-ir-eval /work/tests/vectors/replay.json /work/tests/vectors/cases.json)
else
  (cd /work/dev && lake exe leanto-ir-eval --arg-limit=1000 /work/tests/vectors/replay.json /work/tests/vectors/cases.json)
fi
