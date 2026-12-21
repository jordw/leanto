require_relative "tests/fixtures/small/fixtures/callbacks"

C = Tests::Fixtures::Small::Fixtures::Callbacks

# the functions of CallbacksCheck, each counting its calls; the same lines as Answers.lean
$calls = 0
f = ->(x) { $calls += 1; 3 * x + 1 }
g = ->(a, b) { $calls += 1; 10 * a + b }
even = ->(x) { $calls += 1; x % 2 == 0 }
name = ->(n) { $calls += 1; "n#{n}" }
neg = ->(x) { $calls += 1; 7 - x }

def report(what, value)
  puts "#{what} #{value} calls #{$calls}"
  $calls = 0
end

report("twice", C.twice(f, 5).to_s)
report("combine", C.combine(g, 2, 3).to_s)
report("pick", C.pick(even, 4, 7).to_s + C.pick(even, 5, 7).to_s)
report("label", C.label(name, 12))
report("sumMapped", C.sum_mapped(f, [1, 2, 3, 4]).to_s)
report("iterate", C.iterate(f, 4, 1).to_s)
report("shift", C.shift(neg, "v=", 10))
report("shift negative", C.shift(neg, "v=", 30))
