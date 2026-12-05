# frozen_string_literal: true

# Repro: an array literal (`#[a, b, …]`) prints as nested splats
# `[*[*[*[], a], b], …]` and is rebuilt on every call: O(n²) per lookup
# where Lean builds the table once (a closed term). 300 and 1000 entries.
require_relative "gen/probe/table"
T = Probe::Table
def clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
[[:lookup, 300], [:lookup_l, 300], [:lookup_big, 1000]].each do |m, n|
  T.public_send(m, 1)
  t = clock
  k = 200
  k.times { |i| T.public_send(m, i % n) }
  puts format("%-10s (%4d entries): %8.1f µs per lookup", m, n, (clock - t) / k * 1e6)
end
GC.start
before = GC.stat(:total_allocated_objects)
T.lookup_big(1)
puts "objects allocated by one lookup_big call: #{GC.stat(:total_allocated_objects) - before}"
