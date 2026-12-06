import Shelf
open Shelf.Rb Shelf.Nested

/-- `Line.new(...)` with `line0`'s fields, `over` replacing some (Ruby keyword arguments). -/
def lineRb (over : String := "") : String :=
  s!"N::Line.new(**\{ name: \"café\", qty: 2, tags: [\"x\", \"y\"], level: :high, note: 3, slot: 1, ok: true }.merge({over}))"

def checks : List String := [loadTree "shelf",
  raw "N = Shelf::Nested",
  raw "def path_of; yield; nil; rescue Leanto::Rt::InvalidValueError => e; e.path; end",
  -- values Lean has: the answer is Lean's
  chk "lineSize" s!"N.line_size({lineRb})" (lineSize line0),
  chk "lineSize positional" "N.line_size(N::Line.new(\"café\", 2, [\"x\", \"y\"], :high, 3, 1, true))" (lineSize line0),
  chk "lineSize []" "N.line_size(N::Line[\"café\", 2, [\"x\", \"y\"], :high, 3, 1, true])" (lineSize line0),
  chk "lineSize binary name" s!"N.line_size({lineRb "name: \"café\".b"})" (lineSize line0),
  raw s!"chk(\"binary name converted\", -> \{ {lineRb "name: \"café\".b"}.name.encoding }, Encoding::UTF_8)",
  chk "bump" s!"N.bump({lineRb}).qty" (bump line0).qty,
  chk "with" s!"N.line_size({lineRb}.with(qty: 5))" (lineSize { line0 with qty := 5 }),
  chk "area" "N.area(N::Shape::Tagged.new(label: \"a\", s: N::Shape::Circle.new(r: 2)))" (area (.tagged "a" (.circle 2))),
  chk "label binary" "N.label(N::Shape::Tagged.new(label: \"é\".b, s: N::Shape::Circle.new(r: 2)))" (label (.tagged "é" (.circle 2))),
  chk "areas" "N.areas([N::Shape::Circle.new(r: 1), N::Shape::Circle.new(r: 2)])" (areas [.circle 1, .circle 2]),
  chk "total" "N.total([1, 2, 3])" (total [1, 2, 3]),
  chk "sumOpts" "N.sum_opts([1, nil, -4])" (sumOpts [some 1, none, some (-4)]),
  chk "pairSum" "N.pair_sum([1, 2])" (pairSum (1, 2)),
  chk "lookup" "N.lookup({ \"a\" => 4 }, \"a\")" (lookup (Std.HashMap.ofList [("a", 4)]) "a"),
  chk "lookup binary key" "N.lookup({ \"é\".b => 4 }, \"é\")" (lookup (Std.HashMap.ofList [("é", 4)]) "é"),
  chk "applyTwice" "N.apply_twice(->(x) { x + 1 }, 3)" (applyTwice (· + 1) 3),
  chk "isHigh" "N.is_high(true, :high)" (isHigh true .high),
  chk "posVal" "N.pos_val(N::Pos.new(n: 2))" (posVal ⟨2, by decide⟩),
  chk "posVal of Lean's" "N.pos_val(N.mk_pos(3))" (3 : Nat),
  chk "okOr ok" "N.ok_or(Leanto::Rt::Ok.new(value: 3))" (okOr (.ok 3)),
  chk "okOr error" "N.ok_or(Leanto::Rt::Err.new(error: \"ab\".b))" (okOr (.error "ab")),
  chk "lens binary" "N.lens([\"café\".b, \"x\"])" (lens ["café", "x"]),
  chk "prefixTotals" "N.prefix_totals([1, 2, 3])" (prefixTotals [1, 2, 3]),
  chk "a field named like a constructor" "N.paid(N::Response::Payment.new(p: N::Payment.new(cents: 7)))"
    (paid (.payment ⟨7⟩)),
  -- values Lean does not have: an error, never a result
  raises "the constructor's class for the structure" "Leanto::Rt::InvalidValueError"
    "N::Response::Payment.new(p: N::Response::Payment.new(p: N::Payment.new(cents: 7)))",
  raises "area of a negative radius" "Leanto::Rt::InvalidValueError" "N.area(N::Shape::Circle.new(r: -2))",
  raises "a Float radius" "Leanto::Rt::InvalidValueError" "N::Shape::Circle.new(r: 1.5)",
  raises "a radius given positionally" "Leanto::Rt::InvalidValueError" "N::Shape::Circle.new(-2)",
  raises "a radius given with []" "Leanto::Rt::InvalidValueError" "N::Shape::Circle[r: -2]",
  raises "a radius given by with" "Leanto::Rt::InvalidValueError" "N::Shape::Circle.new(r: 2).with(r: -2)",
  raises "a shape that is not one" "Leanto::Rt::InvalidValueError" "N::Shape::Tagged.new(label: \"a\", s: :circle)",
  raises "a label that is not a string" "Leanto::Rt::InvalidValueError" "N::Shape::Tagged.new(label: 7, s: N::Shape::Circle.new(r: 1))",
  raises "a negative qty" "Leanto::Rt::InvalidValueError" (lineRb "qty: -2"),
  raises "a name that is not text" "Leanto::Rt::InvalidValueError" (lineRb "name: \"\\xff\".b"),
  raises "a tag that is not a string" "Leanto::Rt::InvalidValueError" (lineRb "tags: [\"a\", 1]"),
  raises "tags that are not a list" "Leanto::Rt::InvalidValueError" (lineRb "tags: nil"),
  raises "a level that is none" "Leanto::Rt::InvalidValueError" (lineRb "level: :hihg"),
  raises "a negative note" "Leanto::Rt::InvalidValueError" (lineRb "note: -1"),
  raises "a slot out of Fin 4" "Leanto::Rt::InvalidValueError" (lineRb "slot: 4"),
  raises "ok that is nil" "Leanto::Rt::InvalidValueError" (lineRb "ok: nil"),
  raises "a line changed by with" "Leanto::Rt::InvalidValueError" s!"{lineRb}.with(qty: -1)",
  raises "a list with a non-shape" "Leanto::Rt::InvalidValueError" "N.areas([N::Shape::Circle.new(r: 1), 5])",
  raises "a negative element" "Leanto::Rt::InvalidValueError" "N.total([1, -2])",
  raises "not a list" "Leanto::Rt::InvalidValueError" "N.total(nil)",
  raises "a Float option" "Leanto::Rt::InvalidValueError" "N.sum_opts([1, 1.5])",
  raises "a pair of one" "Leanto::Rt::InvalidValueError" "N.pair_sum([1])",
  raises "a negative in a pair" "Leanto::Rt::InvalidValueError" "N.pair_sum([1, -1])",
  raises "a negative map value" "Leanto::Rt::InvalidValueError" "N.lookup({ \"a\" => -1 }, \"a\")",
  raises "a map key not a string" "Leanto::Rt::InvalidValueError" "N.lookup({ 1 => 1 }, \"a\")",
  raises "a function giving a negative Nat" "Leanto::Rt::InvalidValueError" "N.apply_twice(->(x) { x - 5 }, 3)",
  raises "not a function" "Leanto::Rt::InvalidValueError" "N.apply_twice(3, 3)",
  raises "a nil Bool" "Leanto::Rt::InvalidValueError" "N.is_high(nil, :high)",
  raises "a Pos breaking its invariant" "Leanto::Rt::InvalidValueError" "N::Pos.new(n: 0)",
  raises "an Ok of a negative" "Leanto::Rt::InvalidValueError" "N.ok_or(Leanto::Rt::Ok.new(value: -1))",
  raises "not an Except" "Leanto::Rt::InvalidValueError" "N.ok_or(3)",
  raises "still an ArgumentError" "ArgumentError" "N.total([-1])",
  -- where the error is (a host error's detail, not a Lean value)
  raw "chk(\"path of a tag\", -> { path_of { N::Line.new(name: \"a\", qty: 1, tags: [\"a\", 1], level: :low, note: nil, slot: 0, ok: true) } }, \"Line.tags[1]\")",
  raw "chk(\"path of an argument\", -> { path_of { N.total([1, -2]) } }, \"xs[1]\")",
  raw "chk(\"path in a map\", -> { path_of { N.lookup({ \"a\" => -1 }, \"a\") } }, 'm[\"a\"]')"]

#eval emit checks
