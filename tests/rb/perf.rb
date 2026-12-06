# The scaling benchmarks (Fixtures/Perf.lean) timed in Ruby for
# `bin/test --perf` (port of tests/ts/perf.ts): prints
# `bench<TAB>n<TAB>seconds per call` for every size in tests/perf/benches.tsv.
# Not a test file (bin/test loads *_test.rb only).
require_relative "gen/fixtures/cases"
require_relative "gen/fixtures/host_step"

# Benchmarks host code drives itself: `perf.hostStep`, a state machine fed
# one event per call through its consuming entry point (Lean's
# `perf.hostStep` is the same loop inside Lean).
HOST = {
  "hostStep" => lambda do |n|
    s = Fixtures::HostStep::Log.new(log: [], count: 0)
    (1..n).each { |i| s = Fixtures::HostStep.step_consume(s, i) }
    s.log.length + s.count
  end
}.freeze

def clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)

# Seconds per call: calls repeated for at least 20 ms.
def sample(w, n)
  start = clock
  k = 0
  now = start
  sink = 0
  host = HOST[w]
  while k.zero? || now - start < 0.02
    sink += host ? host.(n) : Fixtures::Cases.run("perf.#{w}", n.to_s).length
    k += 1
    now = clock
  end
  warn "#{w}: empty result" if sink.zero?
  (now - start) / k
end

def median3(w, n) = [sample(w, n), sample(w, n), sample(w, n)].sort[1]

path = ARGV[0] || File.join(__dir__, "../perf/benches.tsv")
File.readlines(path, chomp: true).each do |line|
  next if line.start_with?("#") || line.strip.empty?

  w, sizes = line.split("\t")
  ns = sizes.split.map(&:to_i)
  # warm up for 0.3 s at the smallest size
  t0 = clock
  sample(w, ns.first) while clock - t0 < 0.3
  ns.each do |n|
    t = median3(w, n)
    puts "#{w}\t#{n}\t#{t}"
    $stdout.flush
    break if t > 2
  end
end
