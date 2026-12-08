# frozen_string_literal: true

# Luhn and IBAN validation (Examples/Validators.lean; port of
# tests/ts/validators.test.ts), against tests/vectors/validators.json.
require "json"
require "minitest/autorun"
require_relative "gen/examples/validators"
require_relative "gen/runtime"

class ValidatorsTest < Minitest::Test
  W = Examples::Validators
  R = Leanto::Rt
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/validators.json")))

  # reconstruct the exact double from its IEEE-754 bits
  def fbits(bits) = R.f64_from_bits(Integer(bits))

  def opt(x) = x && x.to_s

  def test_luhn_reproduces_every_lean_verdict_and_check_digit
    assert_equal 110, V["luhn"].length
    V["luhn"].each do |c|
      actual = { "valid" => W.luhn_valid(c["input"]), "checkDigit" => W.luhn_check_digit(c["input"]) }
      assert_equal c.slice(*actual.keys), actual, c["input"]
    end
  end

  def test_iban_reproduces_every_lean_verdict_and_check_digits
    assert_equal 81, V["iban"].length
    V["iban"].each { assert_equal _1["valid"], W.iban_valid(_1["input"]), _1["input"] }
    assert_equal 50, V["ibanCheckDigits"].length
    V["ibanCheckDigits"].each do |c|
      d = W.iban_check_digits(c["country"], c["bban"])
      actual = { "checkDigits" => d, "valid" => W.iban_valid(c["country"] + d + c["bban"]) }
      assert_equal c.slice(*actual.keys), actual, "#{c['country']} #{c['bban']}"
    end
  end

  # Fixed-width fields (Examples/Validators.lean): fits-checks, signed
  # decimal parses that reject on overflow, a Float-to-Int32 wire count, and
  # the 8-bit frame's length/checksum bytes (tests/vectors/validators.json).
  def test_fixed_width_fields
    assert_equal 18, V["fits"].length
    V["fits"].each do |c|
      actual = { "fitsI8" => W.fits_i8(Integer(c["v"])), "fitsI16" => W.fits_i16(Integer(c["v"])), "fitsI32" => W.fits_i32(Integer(c["v"])) }
      assert_equal c.slice(*actual.keys), actual, c["v"]
    end
    assert_equal 25, V["parses"].length
    V["parses"].each do |c|
      actual = { "i8" => opt(W.parse_i8(c["input"])), "i16" => opt(W.parse_i16(c["input"])),
                 "i32" => opt(W.parse_i32(c["input"])), "i64" => opt(W.parse_int64(c["input"])) }
      assert_equal c.slice(*actual.keys), actual, c["input"]
    end
    assert_equal 11, V["floatToI32"].length
    V["floatToI32"].each { assert_equal _1["i32"], W.float_to_i32(fbits(_1["bits"])).to_s, _1["x"] }
    assert_equal 6, V["bytes"].length
    V["bytes"].each do |c|
      actual = { "wireCount" => W.wire_count(c["payload"]).to_s, "checksum" => W.byte_checksum(c["payload"]).to_s }
      assert_equal c.slice(*actual.keys), actual, c["payload"]
    end
    assert_equal 6, V["frames"].length
    V["frames"].each do |c|
      assert_equal c["valid"], W.frame_valid(Integer(c["count"]), Integer(c["checksum"]), c["payload"]), c.inspect
    end
  end
end
