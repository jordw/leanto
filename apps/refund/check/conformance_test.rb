# The generated Ruby against Lean's own runs (vectors/refund.json): fed the
# same responses, the generated workflow takes the same steps, and its
# generated trace recorder writes the trace Lean writes, byte for byte.
require "minitest/autorun"
require "json"
require_relative "../gen/rb/refund/workflow"

class ConformanceTest < Minitest::Test
  W = Refund::Workflow

  def test_vectors
    vectors = JSON.parse(File.read(File.join(__dir__, "../vectors/refund.json")))
    assert_operator vectors.length, :>, 40
    vectors.each_with_index do |v, i|
      run = W.workflow_recorder
      step = run.start(W.refund_request_codec.decode_value(v["input"]))
      v["steps"].each do |e|
        break if e["response"].nil?

        step = run.resume(step.state, W.response_codec.decode_value(e["response"]))
      end
      assert_equal JSON.generate(v), run.text, "vector #{i}"
    end
  end

  def test_resume_before_start
    error = assert_raises(RuntimeError) { W.workflow_recorder.resume(nil, W::Response::Notified.new) }
    assert_match(/resume before start/, error.message)
  end
end
