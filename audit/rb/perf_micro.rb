# frozen_string_literal: true

# Constant-factor costs of the Ruby runtime (run with and without --yjit):
#  1. a map read (`m[k]?`, `getD`, `contains`) on a PMap takes a Mutex for
#     every read, against a plain frozen Hash;
#  2. generated decoders build the codecs of compound fields (`list_codec(…)`,
#     `option_codec(…)`) again for every value decoded, against the same
#     decoder with those codecs built once.
require "json"
require_relative "gen/probe/json"
J = Probe::Json
Rt = Leanto::Rt
def clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
def bench(label, reps)
  yield # warm up
  t = clock
  reps.times { yield }
  dt = (clock - t) / reps
  puts format("  %-58s %9.1f µs", label, dt * 1e6)
  dt
end

puts "#{RUBY_DESCRIPTION}  YJIT: #{defined?(RubyVM::YJIT) && RubyVM::YJIT.enabled?}"
n = 10_000
keys = (0...n).map { |i| "k#{i}" }
pmap = Rt.map_of_list(keys.map { |k| [k, 1] })
hash = keys.to_h { |k| [k, 1] }.freeze
puts "1. #{n} map reads (map_get_d), PMap vs Hash"
a = bench("PMap (generated maps)", 20) { keys.sum { |k| Rt.map_get_d(pmap, k, 0) } }
b = bench("frozen Hash (decoded maps, host maps)", 20) { keys.sum { |k| Rt.map_get_d(hash, k, 0) } }
puts format("  ratio %.1fx", a / b)

docs = (0...2_000).map { |i| J.mk_doc(["a#{i}", "b"]) }
text = Rt.list_codec(J.doc_codec).encode(docs)
# the generated Doc decoder with its field codecs built once
hoisted = lambda do
  items = Rt.list_codec(J.item_codec)
  by_name = Rt.map_codec(Rt.string_codec, Rt.nat_codec)
  tags = Rt.set_codec(Rt.string_codec)
  maybe = Rt.boxed_option_codec(Rt.option_codec(Rt.nat_codec))
  res = Rt.except_codec(Rt.string_codec, Rt.option_codec(Rt.nat_codec))
  pair = Rt.prod_codec(Rt.nat_codec, Rt.string_codec)
  unit = Rt.boxed_option_codec(Rt.unit_codec)
  evs = Rt.list_codec(J.ev_codec)
  Rt::Codec.new(J.doc_codec.method(:encode_value).to_proc, lambda do |j, path|
    o = Rt.decode_object(j, path, "a Doc (an object)")
    J::Doc.new(items: Rt.decode_field(o, path, "items", items), by_name: Rt.decode_field(o, path, "byName", by_name),
               tags: Rt.decode_field(o, path, "tags", tags), maybe: Rt.decode_field(o, path, "maybe", maybe),
               res: Rt.decode_field(o, path, "res", res), pair: Rt.decode_field(o, path, "pair", pair),
               unit: Rt.decode_field(o, path, "unit", unit), evs: Rt.decode_field(o, path, "evs", evs))
  end)
end.()
puts "2. decode 2,000 Docs (#{text.bytesize / 1024} KiB)"
gen = Rt.list_codec(J.doc_codec)
hoi = Rt.list_codec(hoisted)
raise "differ" unless gen.decode(text) == hoi.decode(text)
GC.start
o0 = GC.stat(:total_allocated_objects)
gen.decode(text)
o1 = GC.stat(:total_allocated_objects)
hoi.decode(text)
o2 = GC.stat(:total_allocated_objects)
a = bench("generated decoder", 5) { gen.decode(text) }
b = bench("same decoder, field codecs built once", 5) { hoi.decode(text) }
puts format("  ratio %.2fx; objects allocated %d vs %d", a / b, o1 - o0, o2 - o1)
