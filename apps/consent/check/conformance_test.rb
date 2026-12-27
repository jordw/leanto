# The generated Ruby against Lean's own runs (vectors/consent.json, computed by
# vectors/Vectors.lean): fed the same responses, the generated workflow takes
# the same steps.
require "minitest/autorun"
require "json"
require_relative "../gen/rb/examples/consent"

class ConformanceTest < Minitest::Test
  W = Examples::Consent
  VECTORS = JSON.parse(File.read(File.join(__dir__, "../vectors/consent.json")))
  RECORDS = [W::ActionDesc, W::Policy, W::ConsentRequest, W::State].freeze

  def camel(s) = s.to_s.delete_suffix("_").gsub(/_([a-z0-9])/) { $1.upcase }

  # What Lean's JSON has for a value: a number as a string of digits, a
  # record's fields, and a constructor's name as the "tag" beside its fields.
  def json(v)
    case v
    when Integer then v.to_s
    when true, false, String then v
    when Array then v.map { |x| json(x) }
    else
      tag = RECORDS.include?(v.class) ? {} : { "tag" => v.class.name.split("::").last.sub(/^./, &:downcase) }
      tag.merge(v.to_h.to_h { |k, x| [camel(k), json(x)] })
    end
  end

  def nat(j, key) = Integer(j.fetch(key), 10)

  def action(j)
    W::ActionDesc.new(j.fetch("id"), j.fetch("kind"), j.fetch("target"), j.fetch("params"), nat(j, "amount"), j.fetch("unit"), j.fetch("digest"))
  end

  def request(j)
    policy = j.fetch("policy")
    W::ConsentRequest.new(action(j.fetch("action")), j.fetch("agentId"), nat(j, "requestedAt"), nat(j, "expiresAt"),
                          W::Policy.new(nat(policy, "lowMax"), nat(policy, "mediumMax")))
  end

  def evidence(j)
    case j.fetch("tag")
    when "userMessage" then W::Evidence::UserMessage.new(j.fetch("text"))
    when "reaction" then W::Evidence::Reaction.new(j.fetch("requestId"), j.fetch("up"))
    when "signedLink" then W::Evidence::SignedLink.new(j.fetch("requestId"), j.fetch("digest"), j.fetch("token"))
    when "signedLinkChecked" then W::Evidence::SignedLinkChecked.new(j.fetch("requestId"), j.fetch("digest"), j.fetch("valid"))
    when "modelClaim" then W::Evidence::ModelClaim.new(j.fetch("text"))
    else flunk "evidence #{j}"
    end
  end

  def response(j)
    case j.fetch("tag")
    when "evidenceReceived" then W::Response::EvidenceReceived.new(evidence(j.fetch("ev")))
    when "executeRequested" then W::Response::ExecuteRequested.new(action(j.fetch("action")), nat(j, "now"))
    when "tick" then W::Response::Tick.new(nat(j, "now"))
    when "linkVerdict" then W::Response::LinkVerdict.new(j.fetch("valid"))
    when "actionDone" then W::Response::ActionDone.new(j.fetch("ok"))
    when "notified" then W::Response::Notified.new
    else flunk "response #{j}"
    end
  end

  def test_vectors
    assert_operator VECTORS.length, :>=, 8
    VECTORS.each_with_index do |v, i|
      step = W.start(request(v.fetch("input")))
      steps = v.fetch("steps")
      refute_empty steps, "vector #{i}"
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
