# frozen_string_literal: true

# Semantics every runtime must preserve (Fixtures/Semantics.lean,
# docs/design.md §3.4; port of tests/ts/semantics.test.ts): Nat truncating
# subtraction, division by zero, Euclidean Int division, UIntN wrapping and
# shifts modulo the width, String.length in code points, an enum switch into a
# join point, simultaneous assignment, closures in loops. Replays every case of
# tests/vectors/semantics.json, whose expected values Lean computed
# (tests/vectors/Semantics.lean).
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/semantics"

class SemanticsTest < Minitest::Test
  S = Fixtures::Semantics

  CASES = JSON.parse(File.read(File.join(__dir__, "../vectors/semantics.json")))

  def self.nat(v) = Integer(v, 10)
  def self.nats(v) = v.map { nat(_1) }
  def self.pairs(v) = v.map { |k, x| [nat(k), nat(x)] }

  # Encodes a generated value back into the vectors' JSON form.
  def self.enc(v)
    case v
    when Integer then v.to_s
    when true, false, nil, String then v
    when Array then v.map { enc(_1) }
    else raise ArgumentError, "cannot encode #{v.inspect}"
    end
  end

  # Flattens a right-nested `A × B × …` of `width` components.
  def self.flat(t, width)
    out = []
    (width - 1).times do
      out << enc(t[0])
      t = t[1]
    end
    out << enc(t)
  end

  FNS = {
    "natArith" => ->(a) { flat(S.nat_arith(nat(a[0]), nat(a[1])), 5) },
    "natCmp" => ->(a) { flat(S.nat_cmp(nat(a[0]), nat(a[1])), 4) },
    "natShifts" => ->(a) { flat(S.nat_shifts(nat(a[0]), nat(a[1])), 2) },
    "natBits" => ->(a) { flat(S.nat_bits(nat(a[0]), nat(a[1])), 3) },
    "natPow" => ->(a) { flat(S.nat_pow(nat(a[0]), nat(a[1])), 2) },
    "intArith" => ->(a) { flat(S.int_arith(nat(a[0]), nat(a[1])), 5) },
    "intCmp" => ->(a) { flat(S.int_cmp(nat(a[0]), nat(a[1])), 2) },
    "intUnary" => ->(a) { flat(S.int_unary(nat(a[0])), 3) },
    "u8Arith" => ->(a) { flat(S.u8_arith(nat(a[0]), nat(a[1])), 5) },
    "u8Bits" => ->(a) { flat(S.u8_bits(nat(a[0]), nat(a[1])), 5) },
    "u8Cmp" => ->(a) { flat(S.u8_cmp(nat(a[0]), nat(a[1])), 2) },
    "u8Unary" => ->(a) { flat(S.u8_unary(nat(a[0])), 2) },
    "u8OfNat" => ->(a) { enc(S.u8_of_nat(nat(a[0]))) },
    "u16Arith" => ->(a) { flat(S.u16_arith(nat(a[0]), nat(a[1])), 5) },
    "u16Bits" => ->(a) { flat(S.u16_bits(nat(a[0]), nat(a[1])), 5) },
    "u16Cmp" => ->(a) { flat(S.u16_cmp(nat(a[0]), nat(a[1])), 2) },
    "u16Unary" => ->(a) { flat(S.u16_unary(nat(a[0])), 2) },
    "u16OfNat" => ->(a) { enc(S.u16_of_nat(nat(a[0]))) },
    "u32Arith" => ->(a) { flat(S.u32_arith(nat(a[0]), nat(a[1])), 5) },
    "u32Bits" => ->(a) { flat(S.u32_bits(nat(a[0]), nat(a[1])), 5) },
    "u32Cmp" => ->(a) { flat(S.u32_cmp(nat(a[0]), nat(a[1])), 2) },
    "u32Unary" => ->(a) { flat(S.u32_unary(nat(a[0])), 2) },
    "u32OfNat" => ->(a) { enc(S.u32_of_nat(nat(a[0]))) },
    "u64Arith" => ->(a) { flat(S.u64_arith(nat(a[0]), nat(a[1])), 5) },
    "u64Bits" => ->(a) { flat(S.u64_bits(nat(a[0]), nat(a[1])), 5) },
    "u64Cmp" => ->(a) { flat(S.u64_cmp(nat(a[0]), nat(a[1])), 2) },
    "u64Unary" => ->(a) { flat(S.u64_unary(nat(a[0])), 2) },
    "u64OfNat" => ->(a) { enc(S.u64_of_nat(nat(a[0]))) },
    "u64PairsEq" => ->(a) { enc(S.u64_pairs_eq(nats(a[0]), nats(a[1]))) },
    "strLen" => ->(a) { enc(S.str_len(a[0])) },
    "pick" => ->(a) { enc(S.pick(a[0].to_sym, nat(a[1]))) },
    "swapLoop" => ->(a) { flat(S.swap_loop(nat(a[0]), nat(a[1]), nat(a[2])), 2) },
    "captureLoop" => ->(a) { enc(S.capture_loop(nats(a[0]))) },
    "closures" => ->(a) { enc(S.closures(nats(a[0]))) },
    "selfRefs" => ->(a) { enc(S.self_refs(nats(a[0]))) },
    "adders" => ->(a) { enc(S.adders(nats(a[0]), nat(a[1]))) },
    "pickers" => ->(a) { enc(S.pickers(nats(a[0]), nat(a[1]))) },
    # a `Char` is a string of one code point
    "strChars" => ->(a) { enc(S.str_chars(a[0])) },
    "strOfChars" => ->(a) { enc(S.str_of_chars(a[0])) },
    "strUpper" => ->(a) { enc(S.str_upper(a[0])) },
    "strPush" => ->(a) { flat(S.str_push(a[0], a[1]), 2) },
    "strSplitOn" => ->(a) { enc(S.str_split_on(a[0], a[1])) },
    "charsOps" => ->(a) { flat(S.chars_ops(a[0], a[1]), 3) },
    "charCode" => ->(a) { enc(S.char_code(a[0])) },
    "charOfNat" => ->(a) { enc(S.char_of_nat(nat(a[0]))) },
    "charCmp" => ->(a) { flat(S.char_cmp(a[0], a[1]), 3) },
    "charVsLits" => ->(a) { flat(S.char_vs_lits(a[0]), 3) },
    "charClass" => ->(a) { flat(S.char_class(a[0]), 6) },
    "charCase" => ->(a) { flat(S.char_case(a[0]), 3) },
    # panics return the type's default
    "bangs" => ->(a) { flat(S.bangs(nats(a[0]), nat(a[1])), 3) },
    "arrBang" => ->(a) { enc(S.arr_bang(a[0], nat(a[1]))) },
    "optBang" => ->(a) { enc(S.opt_bang(a[0].nil? ? nil : nat(a[0]))) },
    "panicStr" => ->(a) { enc(S.panic_str(nat(a[0]))) },
    "panicTail" => ->(a) { enc(S.panic_tail(nats(a[0]))) },
    "panicChar" => ->(a) { enc(S.panic_char(a[0])) },
    "setOps" => ->(a) { flat(S.set_ops(nats(a[0]), nats(a[1])), 3) },
    "distinctChars" => ->(a) { flat(S.distinct_chars(a[0]), 2) },
    "foldrOps" => ->(a) { flat(S.foldr_ops(nats(a[0])), 2) },
    "idxOps" => ->(a) { flat(S.idx_ops(nats(a[0])), 4) },
    "setAlgebra" => ->(a) { flat(S.set_algebra(nats(a[0]), nats(a[1])), 6) },
    "mapAlgebra" => ->(a) { flat(S.map_algebra(pairs(a[0]), pairs(a[1])), 3) },
    "orderFree" => ->(a) { flat(S.order_free(nats(a[0]), a[1].map { |k, x| [k, nat(x)] }), 7) },
    "valueKeys" => ->(a) { flat(S.value_keys(pairs(a[0]), a[1].map { |k, x| [k, nat(x)] }), 6) }
  }.freeze

  def test_every_vector_matches_lean
    failures = []
    CASES.each do |c|
      f = FNS[c["fn"]]
      if f.nil?
        failures << "unknown fn #{c['fn']}"
        next
      end
      actual = begin
        f.call(c["args"])
      rescue StandardError => e
        "raised #{e.class}: #{e.message}"
      end
      next if actual == c["result"]

      failures << "#{c['fn']}(#{c['args'].to_json}): expected #{c['result'].to_json}, got #{actual.to_json}"
    end
    assert_empty failures
    assert_operator CASES.size, :>, 7000
  end
end
