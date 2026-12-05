# frozen_string_literal: true

# Repro: `m[k]` with a membership proof (`HashMap.get`, Lean O(1)) is
# `Leanto::Rt.map_get_present` = `PMap#fetch` = `to_h.fetch`, which copies the
# whole map: O(n) per read, so a loop of n reads is quadratic. `m[k]?` (sum_opt)
# is linear. Values are checked against Lean in expect/mapget.rb.
require_relative "gen/probe/mapget"
M = Probe::Mapget
def clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
[1_000, 4_000, 16_000, 64_000].each do |n|
  t = clock
  a = M.sum_get(n)
  t1 = clock - t
  t = clock
  b = M.sum_opt(n)
  t2 = clock - t
  raise "differ" unless a == b

  puts format("n = %6d: sum_get (m[k] with proof) %8.1f ms   sum_opt (m[k]?) %6.1f ms", n, t1 * 1e3, t2 * 1e3)
end
