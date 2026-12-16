def clk = Process.clock_gettime(Process::CLOCK_MONOTONIC)
def ns(reps)
  best = nil
  5.times { t = clk; yield reps; d = (clk - t) * 1e9 / reps; best = d if best.nil? || d < best }
  best
end
R = 500_000
D = Data.define(:value)
class A; attr_reader :value; def initialize(value) = (@value = value; freeze); end
NOARG = Object.new.freeze
class C
  attr_reader :value
  def initialize(v = NOARG, value: NOARG)
    @value = v.equal?(NOARG) ? value : v
    freeze
  end
end
class Cnf
  attr_reader :value
  def initialize(v = NOARG, value: NOARG)
    @value = v.equal?(NOARG) ? value : v
  end
end
class E; attr_reader :value; def initialize(*a, **kw) = (@value = a.empty? ? kw[:value] : a[0]; freeze); end
row = ->(l, &b) { puts "#{l}\t#{ns(R) { |r| i = 0; while i < r; b.call(i); i += 1; end }.round(1)}" }
row.("loop+block baseline") { |i| i }
row.("Data.define") { |i| D.new(i) }
row.("A positional + freeze") { |i| A.new(i) }
row.("C opt positional / value: kw + freeze, called positional") { |i| C.new(i) }
row.("C called keyword") { |i| C.new(value: i) }
row.("C without freeze") { |i| Cnf.new(i) }
row.("E *a, **kw") { |i| E.new(i) }
