require_relative "tests/fixtures/small/fixtures/higher_order"

H = Tests::Fixtures::Small::Fixtures::HigherOrder

[0, 3, 7].each do |x|
  puts "withDef=#{H.with_def(x)}"
  puts "withLambda=#{H.with_lambda(x)}"
  puts "withTwo=#{H.with_two(x)}"
  puts "nested=#{H.nested(x)}"
end
[[2, 5], [0, 4]].each do |x, k|
  puts "withPartial=#{H.with_partial(x, k)}"
end
[[2, 9, 5], [9, 2, 5], [1, 8, 0]].each do |x, y, k|
  puts "withChosen=#{H.with_chosen(x, y, k)}"
end
[[0, 5, 2], [3, 5, 2]].each do |n, x, k|
  puts "iterated=#{H.iterated(n, x, k)}"
end
[[3, 5], [1, 0]].each do |n, x|
  puts "iteratedDef=#{H.iterated_def(n, x)}"
end
