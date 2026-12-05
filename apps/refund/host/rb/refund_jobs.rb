# The Ruby side of the refund workflow, as a Rails app would run it: each
# refund is a job row holding the workflow's state as JSON (through the
# generated codec), so a timer can resume it in another process, hours
# later. Requests that can be answered at once are; a `sleep` schedules a
# timer and returns. Every rule is in the generated code (gen/rb); this file
# performs effects, stores state and records the trace for `leanto replay`.
require "json"
require_relative "../../gen/rb/refund/workflow"

class RefundJobs
  W = Refund::Workflow
  Step = Refund::LeanLib::Leanto_Step
  STEP_CODEC = Refund::LeanLib.leanto_step_codec(W.state_codec, W.request_codec, W.outcome_codec)

  # store: id → row (a Hash: "state", "outcome", "trace", all JSON text);
  # payments: #find(id) → Payment or nil, #record_refund(refund_id:,
  # payment_id:, amount_cents:, provider_ref:); provider: #refund(payment_id,
  # amount_cents, idempotency_key) → ProviderResult; mailer:
  # #deliver(customer, message); timers: #schedule(id, ms)
  def initialize(store:, payments:, provider:, mailer:, timers:)
    @store = store
    @payments = payments
    @provider = provider
    @mailer = mailer
    @timers = timers
  end

  # Start a refund; its outcome, or nil while a timer is pending.
  def submit(id, request)
    trace = { "workflow" => "Refund.workflow", "input" => W.refund_request_codec.encode_value(request), "steps" => [] }
    drive(id, W.start(request), trace)
  end

  # A timer of job `id` fired (the scheduler calls this): resume from the
  # stored state.
  def fire(id)
    row = @store.fetch(id)
    state = W.state_codec.decode(row.fetch("state"))
    trace = JSON.parse(row.fetch("trace"))
    response = W::Response::TimerFired.new
    trace["steps"].last["response"] = W.response_codec.encode_value(response)
    drive(id, W.resume(state, response), trace)
  end

  def trace(id) = @store.fetch(id).fetch("trace")

  private

  def drive(id, step, trace)
    loop do
      trace["steps"] << { "step" => STEP_CODEC.encode_value(step), "response" => nil }
      case step
      in Step::Done[result:]
        @store[id] = { "state" => nil, "outcome" => W.outcome_codec.encode(result), "trace" => JSON.generate(trace) }
        return result
      in Step::Await[state:, request: W::Request::Sleep[ms:]]
        @store[id] = { "state" => W.state_codec.encode(state), "outcome" => nil, "trace" => JSON.generate(trace) }
        @timers.schedule(id, ms)
        return nil
      in Step::Await[state:, request:]
        response = perform(request)
        trace["steps"].last["response"] = W.response_codec.encode_value(response)
        step = W.resume(state, response)
      end
    end
  end

  def perform(request)
    case request
    in W::Request::LoadPayment[payment_id:]
      W::Response::Payment.new(payment: @payments.find(payment_id))
    in W::Request::ProviderRefund[payment_id:, amount_cents:, idempotency_key:]
      W::Response::Provider.new(result: @provider.refund(payment_id, amount_cents, idempotency_key))
    in W::Request::RecordRefund[refund_id:, payment_id:, amount_cents:, provider_ref:]
      @payments.record_refund(refund_id:, payment_id:, amount_cents:, provider_ref:)
      W::Response::Recorded.new
    in W::Request::Notify[customer:, message:]
      @mailer.deliver(customer, message)
      W::Response::Notified.new
    end
  end
end
