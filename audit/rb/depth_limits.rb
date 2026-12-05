# frozen_string_literal: true

# The deepest value each operation survives in Ruby (default VM stack), by
# bisection. Lean computes all of these at 100,000 (audit/rb/probe/expect_depth.lean).
require "json"
require_relative "gen/probe/json"
J = Probe::Json

def max_ok(hi = 200_000)
  lo = 1
  while lo < hi
    mid = (lo + hi + 1) / 2
    ok = begin
      yield(mid)
      true
    rescue SystemStackError
      false
    end
    ok ? lo = mid : hi = mid - 1
  end
  lo
end

deep = ->(n) { ('{"tag":"batch","evs":[' * n) + '{"tag":"nop"}' + (']}' * n) }
puts "JSON.parse(max_nesting: false) of nested arrays: #{max_ok(2_000_000) { |n| JSON.parse(('[' * n) + (']' * n), max_nesting: false) }}"
puts "Ev decode (codec):                              #{max_ok { |n| J.ev_codec.decode(deep.(n)) }}"
ev = ->(n) { (1..n).reduce(J::Ev::Nop.new) { |e, _| J::Ev::Batch.new(evs: [e]) } }
puts "Ev encode (codec), value built in Ruby:         #{max_ok { |n| J.ev_codec.encode(ev.(n)) }}"
puts "ev_depth (generated, non-tail recursion):       #{max_ok { |n| J.ev_depth(n) }}"
puts "ev_count (generated, recursion through map):    #{max_ok { |n| J.ev_count(ev.(n)) }}"
puts "Data#== on two equal deep values:               #{max_ok { |n| ev.(n) == ev.(n) }}"
puts "Data#hash on a deep value:                      #{max_ok { |n| ev.(n).hash }}"
puts "Data#inspect on a deep value:                   #{max_ok { |n| ev.(n).inspect }}"
