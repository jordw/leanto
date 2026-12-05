# frozen_string_literal: true

# Repro: a loop whose body stores a closure capturing the loop's variable is
# kept as recursion (Lower.lean:2437-2441, Unrecurse.lean:294-297: "a loop
# rebinds its parameters"), so it overflows Ruby's stack at ~10,000
# iterations. Lean runs these at any n (expect/closure.rb checks n = 100,000).
require_relative "gen/probe/closure"
C = Probe::Closure
[1_000, 9_000, 10_000, 100_000].each do |n|
  r = C.for_adders(n).last
  puts "for_adders(#{n}).last = #{r}"
rescue SystemStackError => e
  puts "for_adders(#{n}): #{e.class}  (Lean: #{n + 99})"
end
