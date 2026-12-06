# frozen_string_literal: true

# Fixtures.BookingNames: the Ruby names of samples/Ruby's friction log
# (#7, #8, #9, #12), and Lean's results through them
# (tests/vectors/bookingnames.json, from tests/vectors/BookingNames.lean).
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/booking_names"
require_relative "gen/fixtures/nested_fold"

class BookingNamesTest < Minitest::Test
  M = Fixtures::BookingNames

  def vectors = JSON.parse(File.read(File.join(__dir__, "../vectors/bookingnames.json")))

  # A field named `end` keeps its name: Ruby's Data needs no `end_`.
  def test_end_is_a_data_member
    assert_equal %i[start end], M::Slot.members
    s = M::Slot.new(start: 1, end: 3)
    assert_equal 3, s.end
    assert_equal 5, s.with(end: 5).end
    assert_equal({ start: 1, end: 3 }, s.to_h)
    assert_equal M::Slot.new(1, 3), s
    assert_equal %i[start end], M::Event::Book.members
    err = assert_raises(Leanto::Rt::InvalidValueError) { M::Slot.new(start: 1, end: -1) }
    assert_includes err.message, "Slot.end"
  end

  # The parameter Lean names `x✝` (a `match` on it) is named after its type.
  def test_matched_parameter_is_named_after_its_type
    # (only the required ones: RBS's runtime checks (lane rbs) wrap the method
    # in one that also takes *rest, **kw and a block)
    assert_equal [%i[req slots], %i[req event]], M.method(:step).parameters.select { |k, _| k == :req }
    # (lane rbs: RBS rejects the ill-typed call before leanto's check runs;
    # lane rb checks the message)
    return if ENV.key?("RBS_TEST_TARGET")

    err = assert_raises(Leanto::Rt::InvalidValueError) { M.step([], 7) }
    assert_equal "leanto: event: expected an Event, got 7", err.message
  end

  # An enum is a symbol in Ruby and Lean's name in JSON.
  def test_enum_symbols_and_json
    assert_equal %i[over_capacity empty_interval], M::Why
    assert_equal '"overCapacity"', M.why_codec.encode(:over_capacity)
    assert_equal :empty_interval, M.why_codec.decode('"emptyInterval"')
  end

  # Private helpers are snake_case: a clash is numbered, not left in Lean's spelling.
  def test_private_helpers_are_snake_case
    impl = Fixtures::NestedFold::LeanImpl
    names = impl.singleton_class.private_instance_methods(false) + impl.singleton_methods
    assert_includes names, :rev_flat_loop_for_in_prime_loop2
    refute_empty names
    names.each { |n| assert_match(/\A[a-z0-9_]+[?!]?\z/, n.to_s) }
  end

  def test_steps_agree_with_lean
    v = vectors
    v["steps"].each do |c|
      slots = Leanto::Rt.list_codec(M.slot_codec).decode(c["slots"])
      event = M.event_codec.decode(c["event"])
      r = M.step(slots, event)
      if c["ok"]
        assert_instance_of Leanto::Rt::Ok, r
        assert_equal c["ok"], Leanto::Rt.list_codec(M.slot_codec).encode(r.value)
      else
        assert_instance_of Leanto::Rt::Err, r
        assert_equal c["error"], M.why_codec.encode(r.error)
      end
    end
    v["widths"].each do |c|
      s = M.slot_codec.decode(c["slot"])
      assert_equal Integer(c["width"], 10), M.width(s)
      assert_equal s, M.mk_slot(s.start, s.end)
    end
  end
end
