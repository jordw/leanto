# frozen_string_literal: true

# Repro: `List.eraseDups` (any non-empty list) raises ArgumentError. Lean's
# `eraseDupsBy.loop` contains `as.any (r a)`, a partial application of the
# function-valued parameter `r`; Lower.lean:2051 makes it `.apply r [a]` with
# no eta expansion, printed `a3.any?(&r.(head))`, and a Ruby lambda checks
# its arity. (TypeScript: `a3.some(r(head))`, a tsc error TS2554; Python
# `r(head)`, a TypeError.) Lean: eraseDups [5, 1, 5, 2, 1] = [5, 1, 2]
# (checked in expect/coll.rb).
require_relative "gen/probe/coll"
begin
  p Probe::Coll.dedup([5, 1, 5, 2, 1])
rescue ArgumentError => e
  puts "dedup([5, 1, 5, 2, 1]): #{e.class}: #{e.message}  (Lean: [5, 1, 2])"
end
p Probe::Coll.dedup([]) # [] works: the partial application is never reached
