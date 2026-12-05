# frozen_string_literal: true

# Hostile JSON and hostile host values against the generated Ruby codecs
# (audit/rb/gen/probe/json.rb, from audit/rb/probe/Probe/Json.lean).
# Run: bin/dev ruby -w audit/rb/json_hostile.rb
require "json"
require_relative "gen/probe/json"
J = Probe::Json
Rt = Leanto::Rt

def show(label)
  r = yield
  puts "#{label}: => #{r.inspect[0, 160]}"
rescue Rt::DecodeError => e
  puts "#{label}: DecodeError #{e.message[0, 160]}"
rescue StandardError, SystemStackError => e
  puts "#{label}: #{e.class} #{e.message[0, 160]}"
end

item = J.item_codec.encode(J.mk_item("a", 1))
puts "item JSON: #{item}"
obj = JSON.parse(item)
dec = ->(h) { J.item_codec.decode(JSON.generate(h)) }

puts "-- accepted although not JSON (TS JSON.parse rejects these)"
show("comment inside an object") { J.item_codec.decode(item.sub('"qty"', '/* hi */ "qty"')) }
show("// comment at the end") { J.item_codec.decode("#{item} // trailing") }
puts "-- duplicate keys: the last one wins silently"
show("duplicate qty") { J.item_codec.decode(item.sub('"qty":"1"', '"qty":"1","qty":"999"')).qty }
show("duplicate tag in a union") { J.ev_codec.decode('{"tag":"nop","tag":"remove","name":"x"}') }
puts "-- Except with both keys: ok wins"
show("res {ok, error}") { Rt.except_codec(Rt.string_codec, Rt.nat_codec).decode('{"error":"boom","ok":"1"}') }
puts "-- numbers"
show("qty 1e400 (string)") { dec.(obj.merge("qty" => "1e400")) }
show("qty number 5") { dec.(obj.merge("qty" => 5)) }
show("qty 10^5 digits") { dec.(obj.merge("qty" => "9" * 100_000)).qty.bit_length }
show("b 256") { dec.(obj.merge("b" => "256")) }
show("w 2^64") { dec.(obj.merge("w" => "18446744073709551616")) }
show("delta -0") { dec.(obj.merge("delta" => "-0")) }
show("n53 1e400") { Rt.n53_codec.decode("1e400") }
show("n53 9007199254740993") { Rt.n53_codec.decode("9007199254740993") }
show("n53 -0.0") { Rt.n53_codec.decode("-0.0") }
show("n53 1.0") { Rt.n53_codec.decode("1.0") }
puts "-- strings and chars"
show("lone surrogate escape in name") { J.item_codec.decode(item.sub('"name":"a"', '"name":"\\ud800"')) }
show("char of two code points") { dec.(obj.merge("c" => "é")) }
show("invalid UTF-8 bytes in the text") { J.item_codec.decode(item.sub('"name":"a"', "\"name\":\"\xFF\"".b).force_encoding("UTF-8")) }
show("BOM before the document") { J.item_codec.decode("﻿#{item}") }
puts "-- deep nesting"
deep = ->(n) { ('{"tag":"batch","evs":[' * n) + '{"tag":"nop"}' + (']}' * n) }
[1_000, 5_000, 20_000, 100_000].each do |n|
  show("Ev nested #{n} deep: decode") { J.ev_count(J.ev_codec.decode(deep.(n))) }
end
[1_000, 5_000, 20_000].each do |n|
  show("Ev nested #{n} deep: ev_depth + encode") { J.ev_codec.encode(J.ev_depth(n)).length }
end
show("[[[...]]] 1,000,000 deep, through decode") { J.item_codec.decode(('[' * 1_000_000) + (']' * 1_000_000)) }
puts "-- invalid host values are encoded, not rejected"
bad = J::Item.new(name: "x", qty: -5, delta: 1.5, kind: :big, tag: nil, c: "ab", b: 300, w: -1)
show("encode Item(qty: -5, delta: 1.5, tag: nil, c: \"ab\", b: 300, w: -1)") { J.item_codec.encode(bad) }
show("... and decode that back") { J.item_codec.decode(J.item_codec.encode(bad)) }
show("encode Item(kind: :medium)") { J.item_codec.encode(bad.with(kind: :medium)) }
show("Doc with a plain Hash for byName") { J.doc_codec.encode(J.mk_doc(["a"]).with(by_name: { "a" => 1 }, tags: { "t" => nil })) }
show("JSON.generate of a PMap result (not via the codec)") { JSON.generate(J.mk_doc(["a"]).by_name) }
