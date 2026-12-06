# frozen_string_literal: true

# Consuming entry points (`step_consume`, Leanto/Own.lean "The boundary with
# host code"; samples/Java and samples/Ruby: per-request stepping was
# quadratic): host code drives a state machine one event at a time,
# `s = step_consume(s, e)`, and the state's arrays are updated in place.
# Every final state must be Lean's (tests/vectors/HostStep.lean and
# HostStepDup.lean), every array a call hands out must stay as Lean says
# while later consuming calls run, and a plain call must leave its argument
# as it was. With LEANTO_DEV=1 a consumed value passed again raises.
require "json"
require "minitest/autorun"
require_relative "gen/fixtures/host_step"
require_relative "gen/fixtures/host_step_dup"

class ConsumeTest < Minitest::Test
  HS = Fixtures::HostStep
  HD = Fixtures::HostStepDup

  def vectors(name) = JSON.parse(File.read(File.join(__dir__, "../vectors/#{name}.json")))
  def init = HS::Log.new(log: [], count: 0)
  def log_j(s) = { "log" => s.log.map(&:to_s), "count" => s.count.to_s }
  def nats(xs) = xs.map(&:to_s)
  def two_j(t) = { "a" => nats(t.a), "b" => nats(t.b) }

  def test_consuming_entry_points_give_leans_states
    vectors("hoststep").each do |c|
      es = c["events"].map { |e| Integer(e, 10) }
      s = init
      t = init
      r = init
      xs = []
      o = HS::Outer.new(inner: init, name: "o", seen: [])
      outs = []
      es.each do |e|
        s = HS.step_consume(s, e)
        t, x = HS.step_out_consume(t, e)
        outs << x
        r = HS.step_reset_consume(r, e)
        xs = HS.push_event_consume(xs, e)
        o = HS.step_outer_consume(o, e)
      end
      at = c["events"].join(",")
      assert_equal c["step"], log_j(s), at
      assert_equal c["stepOut"], log_j(t), at
      assert_equal c["outs"], nats(outs), at
      assert_equal c["stepReset"], log_j(r), at
      assert_equal c["pushEvent"], nats(xs), at
      assert_equal c["stepOuter"], { "inner" => log_j(o.inner), "name" => o.name, "seen" => nats(o.seen) }, at
      assert_equal c["total"], HS.total(s).to_s, at
    end
  end

  def test_plain_functions_leave_their_arguments_as_they_were
    vectors("hoststep").each do |c|
      s = init
      kept = []
      c["events"].each do |e|
        kept << [s, log_j(s)]
        s = HS.step(s, Integer(e, 10))
      end
      assert_equal c["step"], log_j(s)
      kept.each { |v, j| assert_equal j, log_j(v) }
    end
  end

  def test_frozen_host_arrays_are_copied_not_changed
    xs = [1, 2].freeze
    s = HS::Log.new(log: xs, count: 2)
    s2 = HS.step_consume(s, 3)
    assert_equal [1, 2], xs
    assert_equal [1, 2, 3], s2.log
    assert_equal [1, 2, 5], HS.push_event_consume([1, 2].freeze, 5)
  end

  def test_a_constant_array_put_in_a_state_is_copied
    lean = vectors("hoststep").find { |c| c["events"] == ["0"] }["stepReset"]
    r = HS.step_reset_consume(init, 0)
    [1, 2, 3].each { |e| r = HS.step_reset_consume(r, e) }
    assert_equal lean, log_j(HS.step_reset(init, 0))
    assert_equal lean, log_j(HS.step_reset_consume(init, 0))
  end

  def test_only_functions_that_update_in_place_get_one
    assert_respond_to HS, :step_consume
    refute_respond_to HS, :total_consume
    # these update an array the result holds too: nothing to consume
    refute_respond_to HD, :step_keep_consume
    refute_respond_to HD, :shift_consume
  end

  def test_arrays_a_consuming_call_hands_out_are_the_hosts_own
    vectors("hoststepdup").each do |c|
      d = init
      k = init
      p = init
      cs = init
      # the host's own `t`, which `carry_consume` does not consume
      held = HS::Log.new(log: [1, 2], count: 2)
      tw = HD::Two.new(a: [], b: [])
      sh = HD::Two.new(a: [], b: [])
      dups = []
      keeps = []
      pairs = []
      c["events"].each do |ev|
        e = Integer(ev, 10)
        d, x = HD.step_dup_consume(d, e)
        dups << x
        k, y = HD.step_keep(k, e)
        keeps << y
        p, q = HD.pair_consume(p, e)
        pairs << q
        tw = HD.twin_consume(tw, e)
        sh = HD.shift(sh, e)
        # what a consuming function returns may be consumed in turn
        cs, h = HD.carry_consume(cs, held, e)
        assert_equal c["carried"], log_j(HS.step_reset_consume(h, 9))
      end
      assert_equal c["held"], log_j(held)
      assert_equal c["carry"], log_j(cs)
      at = c["events"].join(",")
      assert_equal c["stepDup"], log_j(d), at
      assert_equal c["dups"], dups.map { nats(_1) }, at
      assert_equal c["stepKeep"], log_j(k), at
      assert_equal c["keeps"], keeps.map { nats(_1) }, at
      assert_equal c["pair"], log_j(p), at
      assert_equal c["pairs"], pairs.map { log_j(_1) }, at
      assert_equal c["twin"], two_j(tw), at
      assert_equal c["shift"], two_j(sh), at
    end
  end

  def test_a_consumed_value_passed_again_raises_in_a_development_build
    Leanto::Rt.dev_checks = true
    s0 = init
    s1 = HS.step_consume(s0, 1)
    err = assert_raises(Leanto::Rt::ConsumedError) { HS.step_consume(s0, 2) }
    assert_match(/\Aleanto: step_consume: s was consumed already/, err.message)
    # the state it returned is the one to use; one returned unchanged too
    s = HS.step_consume(HS.step_consume(s1, 0), 2)
    assert_equal ["1", "2"], nats(s.log)
    xs = []
    HS.push_event_consume(xs, 1)
    assert_raises(Leanto::Rt::ConsumedError) { HS.push_event_consume(xs, 2) }
    # plain functions are not checked
    HS.step(s0, 2)
  ensure
    Leanto::Rt.dev_checks = false
  end
end
