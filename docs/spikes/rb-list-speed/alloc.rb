require_relative "/work/tests/rb/gen/runtime"
Rt = ::Leanto::Rt
def clk = Process.clock_gettime(Process::CLOCK_MONOTONIC)
def ns(reps)
  best = nil
  5.times { t = clk; yield reps; d = (clk - t) * 1e9 / reps; best = d if best.nil? || d < best }
  best
end
R = 500_000
SomeS = Struct.new(:value)
class SomeC; attr_reader :value; def initialize(v) = (@value = v); end
SomeDP = Data.define(:value)
ConsS = Struct.new(:head, :tail)
row = ->(l, &b) { puts "#{l}\t#{ns(R) { |r| i = 0; while i < r; b.call(i); i += 1; end }.round(1)}" }
row.("block call only (baseline)") { |i| i }
row.("Rt::Some.new(i)  [Data.define]") { |i| Rt::Some.new(i) }
row.("Data.define positional, own constant") { |i| SomeDP.new(i) }
row.("Data.define keyword value:") { |i| SomeDP.new(value: i) }
row.("Struct.new(:value)") { |i| SomeS.new(i) }
row.("plain class, attr_reader") { |i| SomeC.new(i) }
row.("Rt::Cons.new(i, nil)  [plain class]") { |i| Rt::Cons.new(i, nil) }
row.("Struct cons") { |i| ConsS.new(i, nil) }
row.("[i] (array literal)") { |i| [i] }
