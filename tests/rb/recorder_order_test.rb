# frozen_string_literal: true

# The Ruby trace recorder (runtime/rb WorkflowRecorder) writes each value as
# text when it records it, and a response only together with the step
# `resume` returned for it. No expected value here: each test compares the
# recorder's own trace before and after something the host does.
require "minitest/autorun"
require_relative "gen/fixtures/recorder"
require_relative "gen/fixtures/lean_lib"

class RecorderOrderTest < Minitest::Test
  R = Fixtures::Recorder

  def input(label)
    R::EchoInput.new(label: label, count: 1, ratio: 0.5)
  end

  # Generated values share the host's strings: a buffer the host reuses must
  # not rewrite what was already recorded.
  def test_a_host_string_changed_later_does_not_change_the_trace
    label = +"abc"
    run = R.echo_workflow_recorder
    run.start(input(label))
    before = run.text
    label << "XYZ"
    assert_equal before, run.text
  end

  # A `resume` that raises must leave the request unanswered: a response with
  # no step after it is a divergence to `leanto replay`, never agreement.
  def test_a_resume_that_raises_leaves_the_request_unanswered
    w = R::LeanImpl.echo_workflow
    run = Leanto::Rt::WorkflowRecorder.new(
      "Fixtures.Recorder.echoWorkflow", w.start, ->(_s, _r) { raise "host failure" },
      input: R.echo_input_codec,
      step: Fixtures::LeanLib.leanto_step_codec(R.echo_state_codec, R.echo_request_codec, R.echo_outcome_codec),
      response: Leanto::Rt.option_codec(Leanto::Rt.string_codec)
    )
    step = run.start(input(+"abc"))
    before = run.text
    assert_raises(RuntimeError) { run.resume(step.state, "x") }
    assert_equal before, run.text
  end
end
