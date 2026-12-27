require_relative "tests/fixtures/small/fixtures/callbacks_decide"

C = Tests::Fixtures::Small::Fixtures::CallbacksDecide

# the functions of Answers.lean, each counting its calls; the same lines
$calls = 0
score = ->(x) { $calls += 1; 3 * x + 1 }
name = ->(n) { $calls += 1; "n#{n}" }

def report(what, value)
  puts "#{what} #{value} calls #{$calls}"
  $calls = 0
end

report("atLeast", C.at_least(score, 10, 3))
report("atLeast not", C.at_least(score, 11, 3))
report("within", C.within(score, 4, 9, 1, 3))
report("within not", C.within(score, 5, 9, 1, 3))
report("same", C.same(name, 12, "n12"))
report("same not", C.same(name, 12, "n1"))
report("count", C.count(score, 5, [1, 2, 3, 4]))
