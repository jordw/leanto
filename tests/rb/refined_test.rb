# frozen_string_literal: true

# Decoders of refined types (Fixtures.Refined, audit finding H5; port of
# tests/ts/refined.test.ts): every case of tests/vectors/refined.json (Lean's
# verdicts, tests/vectors/Refined.lean) is decoded; a value Lean has must
# decode, encode back to the same text and give Lean's result; JSON no Lean
# value encodes to must raise DecodeError with the message Lean gives.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/refined"

class RefinedTest < Minitest::Test
  R = Fixtures::Refined
  XS = [10, 20, 30, 40].freeze

  # Per type: its codec, and the function whose result Lean gives (as the vectors write it).
  TYPES = {
    "Table" => [R.table_codec, ->(t) { R.at_cursor(t).to_s }],
    "Grid" => [R.grid_codec, nil],
    "Pos" => [R.pos_codec, ->(p) { R.pos_fact(p) }],
    "Range" => [R.range_codec, ->(r) { R.range_width(r).to_s }],
    "Cursor" => [R.cursor_codec, ->(c) { R.cursor_at(XS, c).to_s }],
    "Evens" => [R.evens_codec, nil],
    "Shape" => [R.shape_codec, ->(s) { R.shape_area(s).to_s }],
    "Boxes" => [R.boxes_codec, nil]
  }.freeze

  def test_decoders_accept_and_reject_as_lean_does
    cases = JSON.parse(File.read(File.join(__dir__, "../vectors/refined.json")))
    refute_empty cases
    cases.each do |c|
      codec, f = TYPES.fetch(c["type"])
      label = "#{c['type']} #{c['json']}"
      if c.key?("error")
        e = assert_raises(Leanto::Rt::DecodeError, label) { codec.decode(c["json"]) }
        assert_equal c["error"], e.message, label
      else
        v = codec.decode(c["json"])
        assert_equal c["json"], codec.encode(v), label
        if f.nil? then assert_nil c["result"], label else assert_equal c["result"], f.(v), label end
      end
    end
  end
end
