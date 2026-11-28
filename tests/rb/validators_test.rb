# frozen_string_literal: true

# Luhn and IBAN validation (Examples/Validators.lean; port of
# tests/ts/validators.test.ts), against tests/vectors/validators.json.
require "json"
require "minitest/autorun"
require_relative "gen/examples/validators"

class ValidatorsTest < Minitest::Test
  W = Examples::Validators
  V = JSON.parse(File.read(File.join(__dir__, "../vectors/validators.json")))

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
end
