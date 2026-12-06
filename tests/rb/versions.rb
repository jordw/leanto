# The memory case of `bin/test --perf` (tests/perf/versions.py): a host keeps
# version 0 of a 10-key map and applies 400,000 updates to the newest. Prints
# `updates<TAB>bytes live` after 0, 100,000 and 400,000 updates, with version
# 0 and the newest alive. Not a test file (bin/test loads *_test.rb only).
require "objspace"
require_relative "gen/runtime"

RT = Leanto::Rt

def live
  3.times { GC.start(full_mark: true, immediate_sweep: true) }
  ObjectSpace.memsize_of_all
end

def bump(m, k) = RT.map_insert(m, k, RT.map_get_d(m, k, 0) + 1)

kept = (0...10).reduce(RT.map_empty) { |m, k| bump(m, k) }
m = kept
done = 0
[0, 100_000, 400_000].each do |n|
  (done...n).each { |i| m = bump(m, i % 10) }
  done = n
  puts "#{n}\t#{live}"
end
raise "kept version changed" unless kept.to_h == (0...10).to_h { |k| [k, 1] }
raise "newest version wrong" unless m[3] == 40_001
