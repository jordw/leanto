require_relative "/work/tests/rb/gen/fixtures/list_loop_perf"
Rt = ::Leanto::Rt
L = ::Fixtures::LeanLib
def clk = Process.clock_gettime(Process::CLOCK_MONOTONIC)
def ns(reps)  # ns per rep, best of 5
  best = nil
  5.times do
    t = clk; yield reps; d = (clk - t) * 1e9 / reps
    best = d if best.nil? || d < best
  end
  best
end
xs = Rt.list_range(16000)
arr = (0...16000).to_a
R = 200_000
puts "== listGet: one lookup at walk distance k (generated list_get_internal), ns"
pts = [0, 1, 2, 4, 8, 16, 32, 63].map do |k|
  t = ns(R) { |r| i = 0; while i < r; L.list_get_internal(xs, k); i += 1; end }
  puts "k=#{k}\t#{t.round(1)}"
  [k, t]
end
n = pts.size; sx = pts.sum { _1[0] }; sy = pts.sum { _1[1] }
sxx = pts.sum { _1[0]**2 }; sxy = pts.sum { _1[0] * _1[1] }
b = (n * sxy - sx * sy) / (n * sxx - sx**2); a = (sy - b * sx) / n
puts "fit: #{a.round(1)} ns per call + #{b.round(1)} ns per cell"
puts "== the rest of one listGet iteration, ns"
puts "empty while (counter)\t#{ns(R) { |r| i = 0; while i < r; i += 1; end }.round(1)}"
puts "array index arr[k] + Some.new (main's lookup)\t#{ns(R) { |r| i = 0; while i < r; Rt::Some.new(arr[i & 63]); i += 1; end }.round(1)}"
puts "foldl over 16000 cells, block acc+get_d(NONE) per cell\t#{(ns(20) { |r| r.times { Rt.list_foldl(0, xs) { |acc, j| acc + Rt.option_get_d(Rt::NONE, Rt.nat_mod(j, 64)) } } } / 16000).round(1)}"
puts "whole listGet(16000) per iteration\t#{(ns(5) { |r| r.times { Fixtures::ListLoopPerf::LeanImpl.send(:list_get_sum, xs, 16000) } } / 16000).round(1)}"
puts "== one cell, built up (loop over 64-cell windows), ns per cell"
c64 = Rt.list_range(64)
cell = ->(label, &blk) { puts "#{label}\t#{(ns(R / 8) { |r| r.times { blk.call } } / 64).round(1)}" }
cell.("while + counter only") { k = 64; while k > 0; k -= 1; end }
cell.("+ x = x.tail") { x = c64; k = 64; while k > 0; x = x.tail; k -= 1; end }
cell.("+ nil? test") { x = c64; k = 64; while true; break if x.nil?; x = x.tail; k -= 1; end }
cell.("+ head read") { x = c64; k = 64; while true; break if x.nil?; h = x.head; x = x.tail; k -= 1; end }
cell.("+ k == 0 test") { x = c64; k = 100; while true; break if x.nil?; h = x.head; break if k == 0; x = x.tail; k -= 1; end }
cell.("+ ternary k > 1 ? k - 1 : 0") { x = c64; k = 100; while true; break if x.nil?; h = x.head; break if k == 0; n = k > 1 ? k - 1 : 0; x = x.tail; k = n; end }
cell.("+ parallel assign (generated form)") { x = c64; k = 100; while true; break if x.nil?; h = x.head; break if k == 0; n = k > 1 ? k - 1 : 0; x, k = x.tail, n; next; end }
cell.("Rt.nat_sub call instead of ternary") { x = c64; k = 100; while true; break if x.nil?; h = x.head; break if k == 0; n = Rt.nat_sub(k, 1); x, k = x.tail, n; next; end }
cell.("array walk for comparison: a[i] for i in 0..63") { a = arr; i = 0; while i < 64; h = a[i]; i += 1; end }
