# frozen_string_literal: true

# The API JSON codecs (docs/proposals/api-json.md, `--json api`) against Lean's
# own vectors: every case of tests/vectors/apicodecs.json (from
# tests/vectors/ApiCodecs.lean, written by `Leanto.EncodeApiJson` and
# `Leanto.DecodeApiJson`) is replayed here, port of tests/py/apicodec_test.py.
#   encode: the value the kind and args name encodes to the JSON text exactly,
#     and that text decodes back to the value;
#   decode: the JSON text is accepted, and the decoded value encodes to the Lean text;
#   reject: the JSON text is rejected with Lean's error, word for word.
require "json"
require "minitest/autorun"
require_relative "apigen/fixtures/api_json"

class ApiCodecTest < Minitest::Test
  Rt = Leanto::Rt
  A = Fixtures::ApiJson

  VECTORS = JSON.parse(File.read(File.join(__dir__, "../vectors/apicodecs.json")))

  CODECS = {
    "bytes" => A.bytes_api_codec,
    "counts" => A.counts_api_codec,
    "dict" => A.dict_api_codec,
    "labels" => A.labels_api_codec,
    "event" => A.event_api_codec,
    "mixed" => A.mixed_api_codec,
    "stock" => A.stock_api_codec,
  }.freeze

  # The values of tests/vectors/ApiCodecs.lean's sampleStock, sampleMixed and encCase kinds.
  STOCK0 = A::Stock.new(
    "a-1", 7, 250, 4294967295, 2**70,
    Rt.map_of_list([["zeta", 1], ["alpha", 2], ["Éclair", 3]]),
    Rt.map_of_list([[10, 65535], [2, 0]]),
    Rt.tmap_of_list(nil, [["b", 255], ["a", 0]]),
    "x\"y\n", :high
  ).freeze
  STOCK1 = A::Stock.new(
    "", 0, 0, 0, 0, Rt.map_of_list([]), Rt.map_of_list([]), Rt.tmap_of_list(nil, []), nil, :low
  ).freeze
  MIXED0 = A::Mixed.new(
    [255, 9007199254740991], Rt::Ok.new(65535), 3, Rt::Some.new(nil), [0, 4294967295]
  ).freeze
  MIXED1 = A::Mixed.new([0, 0], Rt::Err.new("bad"), nil, nil, []).freeze

  BUILDERS = {
    "stock" => ->(a) { a[0] == "0" ? STOCK0 : STOCK1 },
    "event" => lambda { |a|
      case a[0]
      when "added" then A::Event::Added.new(STOCK0)
      when "bumped" then A::Event::Bumped.new(255)
      else A::Event::Gone.new
      end
    },
    "mixed" => ->(a) { a[0] == "0" ? MIXED0 : MIXED1 },
    "bytes" => ->(a) { a[0] == "max" ? A::Bytes.new(255, 65535, 4294967295) : A::Bytes.new(0, 0, 0) },
    "counts" => ->(a) { a[0] == "max" ? A::Counts.new(9007199254740991, -9007199254740991) : A::Counts.new(0, 0) },
    "dict" => ->(a) {
      pairs = a[0] == "keys" ? [["9", 1], ["10", 2], ["b", 3], ["007", 4], ["-1", 5], ["2147483648", 6]] : [["b", 1], ["a", 255], ["é", 7]]
      A::Dict.new(Rt.map_of_list(pairs))
    },
  }.freeze

  def test_api_codecs_agree_with_lean_on_every_vector
    seen = []
    refute_empty VECTORS, "no vectors"
    VECTORS.each do |v|
      case v["op"]
      when "encode"
        kind = v["kind"]
        label = "encode #{kind} #{v['args'].join(' ')}"
        builder = BUILDERS.fetch(kind) { flunk "no Ruby builder for #{kind}" }
        seen << kind
        codec = CODECS.fetch(kind)
        value = builder.(v["args"])
        assert_equal v["json"], codec.encode(value), "#{label}: encode differs"
        assert_equal v["json"], codec.encode(codec.decode(v["json"])), "#{label}: decode(Lean's JSON) does not encode back to it"
      when "decode"
        codec = CODECS.fetch(v["type"])
        assert_equal v["value"], codec.encode(codec.decode(v["json"])), "decode #{v['type']} #{v['json']}"
      when "reject"
        codec = CODECS.fetch(v["type"])
        err = assert_raises(Rt::DecodeError, "reject #{v['type']} #{v['json']}") { codec.decode(v["json"]) }
        assert_equal v["error"], err.message, "reject #{v['type']} #{v['json']}"
      else
        flunk "unknown op #{v['op']}"
      end
    end
    assert_equal BUILDERS.keys.sort, seen.uniq.sort, "a Ruby builder has no Lean vector"
  end

  # Lean's parser turns a lone surrogate into U+FFFD, escaped or raw (the raw
  # form is the surrogate's UTF-8 bytes, CESU-8, in the text).
  def test_api_codecs_read_a_raw_lone_surrogate_in_a_map_key_as_u_fffd
    text = "{\"m\":{\"".b + [0xed, 0xa0, 0x80].pack("C*") + "\":1}}".b
    codec = CODECS.fetch("dict")
    assert_equal '{"m":{"�":1}}', codec.encode(codec.decode(text))
  end
end
