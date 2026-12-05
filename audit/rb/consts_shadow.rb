# frozen_string_literal: true

# Repro: generated code names `Leanto::Rt`, `String` and `Array` without a
# leading `::`, so a Lean type or module of that name shadows them.
require_relative "gen/probe/consts"
require_relative "gen/probe/string"
C = Probe::Consts
def try(label)
  r = yield
  puts "#{label}: ok #{r.inspect}"
rescue StandardError => e
  puts "#{label}: #{e.class}: #{e.message}"
end
try("Probe::Consts.use_all (struct named Leanto)") do
  C.use_all(C::Leanto.new(n: 5), C::Some.new(v: 1), C::Ok.new(v: 1), C::Comparable.new(v: 1), C::Struct.new(v: 1), C::Set.new(v: 1), C::Data.new(v: 1))
end
try("Probe::Consts.maybe(0)") { C.maybe(0) }
try("Probe::Consts.str_build(3)") { C.str_build(3) }
try("Probe::Consts.leanto_codec.decode") { C.leanto_codec.decode('{"n":"1"}') }
try("Probe::String.build(3) (module named String)") { Probe::String.build(3) }
try("Probe::String.reps(2) before probe/array.rb is loaded") { Probe::String.reps(2) }
require_relative "gen/probe/array"
try("Probe::String.reps(2) after probe/array.rb (Lean module Probe.Array') is loaded") { Probe::String.reps(2) }
