import Shelf
open Shelf.Rb Shelf.Deep

def checks : List String := [loadTree "shelf",
  raw "D = Shelf::Deep",
  raw "def deep_json(k) = (+'{\"tag\":\"batch\",\"evs\":[') * k + '{\"tag\":\"leaf\",\"n\":\"7\"}' + (+']}') * k",
  chk "deep_json 3 is Lean's" "deep_json(3)" (nested 3),
  chk "encode 50" "D.ev_codec.encode(D.mk(50))" (nested 50),
  chk "round trip 50" "D.ev_codec.encode(D.ev_codec.decode(deep_json(50)))" (nested 50),
  raises "decode 5,000 levels" "Leanto::Rt::DecodeError" "D.ev_codec.decode(deep_json(5_000))",
  raises "decode 20,000 levels" "Leanto::Rt::DecodeError" "D.ev_codec.decode(deep_json(20_000))",
  raises "parse 100,000 levels" "Leanto::Rt::DecodeError" "D.ev_codec.decode('[' * 100_000 + ']' * 100_000)",
  raises "encode 100,000 levels" "Leanto::Rt::EncodeError"
    "D.ev_codec.encode((1..100_000).reduce(D::Ev::Leaf.new(n: 7)) { |e, _| D::Ev::Batch.new(evs: [e]) })"]

#eval emit checks
