require_relative "tests/fixtures/small/fixtures/callbacks"

C = Tests::Fixtures::Small::Fixtures::Callbacks

# the same functions as Answers.lean's: f x = 3 x + 1, g a b = 10 a + b, even, name n = "n" ++ n, neg x = 7 - x
f = ->(x) { 3 * x + 1 }
g = ->(a, b) { 10 * a + b }
even = ->(x) { x % 2 == 0 }
name = ->(n) { "n#{n}" }
neg = ->(x) { 7 - x }

if __FILE__ == $PROGRAM_NAME
  puts "twice #{C.twice(f, 5)}"
  puts "combine #{C.combine(g, 2, 3)}"
  puts "pick #{C.pick(even, 4, 7)} #{C.pick(even, 5, 7)}"
  puts "label #{C.label(name, 12)}"
  puts "sumMapped #{C.sum_mapped(f, [1, 2, 3, 4])}"
  puts "iterate #{C.iterate(f, 4, 1)}"
  puts "shift #{C.shift(neg, "v=", 10)} #{C.shift(neg, "v=", 3)}"
end
