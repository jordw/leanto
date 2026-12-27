# The generated Ruby against Lean's own runs (vectors/refund.json, computed by
# vectors/Vectors.lean): fed the same responses, the generated workflow takes
# the same steps.
require "minitest/autorun"
require "json"
require_relative "../gen/rb/refund/workflow"

class ConformanceTest < Minitest::Test
  W = Refund::Workflow
  VECTORS = JSON.parse(File.read(File.join(__dir__, "../vectors/refund.json")))
  RECORDS = [W::Payment, W::RefundRequest, W::State].freeze

  def camel(s) = s.to_s.delete_suffix("_").gsub(/_([a-z0-9])/) { $1.upcase }

  # What Lean's JSON has for a value: a number as a string of digits, a
  # record's fields, and a constructor's name as the "tag" beside its fields.
  def json(v)
    case v
    when Integer then v.to_s
    when nil, String then v
    else
      tag = RECORDS.include?(v.class) ? {} : { "tag" => v.class.name.split("::").last.sub(/^./, &:downcase) }
      tag.merge(v.to_h.to_h { |k, x| [camel(k), json(x)] })
    end
  end

  def request(j) = W::RefundRequest.new(j.fetch("refundId"), j.fetch("paymentId"), Integer(j.fetch("amountCents"), 10), j.fetch("reason"))

  def payment(j)
    j && W::Payment.new(j.fetch("id"), j.fetch("customer"), Integer(j.fetch("amountCents"), 10), Integer(j.fetch("refundedCents"), 10))
  end

  def result(j)
    case j.fetch("tag")
    when "accepted" then W::ProviderResult::Accepted.new(j.fetch("ref"))
    when "declined" then W::ProviderResult::Declined.new(j.fetch("reason"))
    when "unavailable" then W::ProviderResult::Unavailable.new
    else flunk "result #{j}"
    end
  end

  def lookup(j)
    case j.fetch("tag")
    when "found" then W::Lookup::Found.new(j.fetch("ref"))
    when "absent" then W::Lookup::Absent.new
    when "unavailable" then W::Lookup::Unavailable.new
    else flunk "lookup #{j}"
    end
  end

  def response(j)
    case j.fetch("tag")
    when "payment" then W::Response::Payment.new(payment(j.fetch("payment")))
    when "provider" then W::Response::Provider.new(result(j.fetch("result")))
    when "timerFired" then W::Response::TimerFired.new
    when "recorded" then W::Response::Recorded.new
    when "lookup" then W::Response::Lookup.new(lookup(j.fetch("result")))
    when "notified" then W::Response::Notified.new
    else flunk "response #{j}"
    end
  end

  def test_vectors
    assert_operator VECTORS.length, :>, 40
    assert_equal %w[Refund.reconciliation Refund.workflow], VECTORS.map { |v| v.fetch("workflow") }.uniq.sort
    VECTORS.each_with_index do |v, i|
      input = request(v.fetch("input"))
      step = { "Refund.workflow" => -> { W.start(input) }, "Refund.reconciliation" => -> { W.reconcile(input) } }.fetch(v.fetch("workflow")).call
      steps = v.fetch("steps")
      steps.each_with_index do |e, k|
        assert_equal e.fetch("step"), json(step), "vector #{i}, step #{k}"
        r = e.fetch("response")
        if r.nil?
          assert_equal steps.length - 1, k, "vector #{i}"
          break
        end
        assert_instance_of W::Step::Await, step, "vector #{i}, step #{k}"
        step = W.resume(step.state, response(r))
      end
    end
  end
end
