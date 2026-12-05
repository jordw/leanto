# The generated Ruby against Lean's own runs (vectors/refund.json): fed the
# same responses, the generated workflow takes the same steps, which encode
# to the same JSON.
require "minitest/autorun"
require "json"
require_relative "../gen/rb/refund/workflow"

class ConformanceTest < Minitest::Test
  W = Refund::Workflow
  STEP = Refund::LeanLib.leanto_step_codec(W.state_codec, W.request_codec, W.outcome_codec)

  def test_vectors
    vectors = JSON.parse(File.read(File.join(__dir__, "../vectors/refund.json")))
    assert_operator vectors.length, :>, 40
    vectors.each_with_index do |v, i|
      step = W.start(W.refund_request_codec.decode_value(v["input"]))
      v["steps"].each_with_index do |e, k|
        assert_equal e["step"], STEP.encode_value(step), "vector #{i}, step #{k}"
        break if e["response"].nil?
        step = W.resume(step.state, W.response_codec.decode_value(e["response"]))
      end
    end
  end
end
