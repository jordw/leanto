# frozen_string_literal: true

# Generated code from a non-main Ractor (Ruby 3.4, experimental): plain
# functions work; codecs and maps do not (module instance variables for the
# memoized codecs, unshareable lambdas in Leanto::Rt constants, a Mutex in PMap).
Warning[:experimental] = false
require_relative "gen/probe/json"
require_relative "gen/probe/mapget"
[["Probe::Mapget.sum_opt(10)  (a HashMap)", -> { Probe::Mapget.sum_opt(10) }],
 ["Probe::Json.mk_item(\"a\", 1).qty", -> { Probe::Json.mk_item("a", 1).qty }],
 ["Probe::Json.item_codec.encode(...)", -> { Probe::Json.item_codec.encode(Probe::Json.mk_item("a", 1)) }],
 ["Leanto::Rt.nat_codec.decode('\"1\"')", -> { Leanto::Rt.nat_codec.decode('"1"') }]].each do |label, _f|
  r = Ractor.new(label) do |l|
    case l
    when /sum_opt/ then Probe::Mapget.sum_opt(10)
    when /mk_item/ then Probe::Json.mk_item("a", 1).qty
    when /item_codec/ then Probe::Json.item_codec.encode(Probe::Json.mk_item("a", 1))
    else Leanto::Rt.nat_codec.decode('"1"')
    end
  rescue Exception => e # rubocop:disable Lint/RescueException
    "#{e.class}: #{e.message[0, 120]}"
  end
  puts "#{label}: #{r.take.inspect}"
end
