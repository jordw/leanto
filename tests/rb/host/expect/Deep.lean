import Shelf
open Shelf.Rb Shelf.Deep

def checks : List String := [loadTree "shelf",
  raw "D = Shelf::Deep",
  raw "def deep_json(k) = (+'{\"tag\":\"batch\",\"evs\":[') * k + '{\"tag\":\"leaf\",\"n\":\"7\"}' + (+']}') * k",
  chk "deep_json 3 is Lean's" "deep_json(3)" (nested 3),
  chk "encode 50" "D.ev_codec.encode(D.mk(50))" (nested 50),
  chk "round trip 50" "D.ev_codec.encode(D.ev_codec.decode(deep_json(50)))" (nested 50),
  -- recursion through a lambda (`attach.map`, `foldl`) runs on Ruby's
  -- stack: Lean's values at small depths, and past the stack the entry
  -- point's own error (docs/limitations.md, "Recursion depth"); the codecs
  -- move to a fresh stack every 25 levels and reach Lean's depths
  chk "evCount 1,000" "D.ev_count(D.mk(1_000))" (evCount (nest 1000)),
  chk "evSum 1,000" "D.ev_sum(D.mk(1_000))" (evSum (nest 1000)),
  raises "evCount 100,000 is too deep" "Leanto::Rt::RecursionTooDeepError" "D.ev_count((1..100_000).reduce(D::Ev::Leaf.new(n: 7)) { |e, _| D::Ev::Batch.new(evs: [e]) })",
  raises "mk 100,000 is too deep" "Leanto::Rt::RecursionTooDeepError" "D.mk(100_000)",
  chk "decode 1,000 levels" "D.ev_count(D.ev_codec.decode(deep_json(1_000)))" (evCount (nest 1000)),
  chk "round trip 20,000 levels" "D.ev_codec.encode(D.ev_codec.decode(deep_json(20_000))) == deep_json(20_000)" true,
  chk "decode in a thread" "Thread.new { D.ev_count(D.ev_codec.decode(deep_json(200))) }.value" (evCount (nest 200)),
  raises "decode deeper than MAX_NESTING" "Leanto::Rt::DecodeError" "D.ev_codec.decode(deep_json(60_000))",
  raises "parse 100,000 levels" "Leanto::Rt::DecodeError" "D.ev_codec.decode('[' * 100_000 + ']' * 100_000)",
  chk "encode 100,000 levels built by the host"
    "D.ev_codec.encode((1..100_000).reduce(D::Ev::Leaf.new(n: 7)) { |e, _| D::Ev::Batch.new(evs: [e]) }) == deep_json(100_000)" true]

#eval emit checks
