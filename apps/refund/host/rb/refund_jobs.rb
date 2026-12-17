# The Ruby side of the refund workflow, as a Rails app would run it: each
# refund is a job row holding the workflow's run as JSON (the step through the
# generated encode/decode functions), so a timer can resume it in another
# process, hours later. Requests that can be answered at once are; a `sleep`
# schedules a timer and returns. Every rule is in the generated code (gen/rb);
# this file performs effects, stores runs and writes the trace for `leanto
# replay` (workflow_trace of the run).
require "json"
require_relative "../../gen/rb/refund/workflow"

class RefundJobs
  W = Refund::Workflow
  Step = W::Step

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
    drive(id, W.workflow_start(request))
  end

  # A timer of job `id` fired (the scheduler calls this): resume from the
  # stored run.
  def fire(id)
    drive(id, W.workflow_next(load_run(@store.fetch(id).fetch("run")), W::Response::TimerFired.new))
  end

  def trace(id) = W.workflow_trace(load_run(@store.fetch(id).fetch("run")))

  private

  def drive(id, run)
    loop do
      case run.step
      in Step::Done[result:]
        @store[id] = { "state" => nil, "outcome" => W.encode_outcome(result), "run" => dump_run(run) }
        return result
      in Step::Await[state:, request: W::Request::Sleep[ms:]]
        @store[id] = { "state" => W.encode_state(state), "outcome" => nil, "run" => dump_run(run) }
        @timers.schedule(id, ms)
        return nil
      in Step::Await[request:]
        run = W.workflow_next(run, perform(request))
      end
    end
  end

  # A run is a plain value: the step, the input's JSON text and the entries
  # recorded so far (newest first, each one JSON text).
  def dump_run(run)
    JSON.generate("step" => W.encode_step(run.step), "input" => run.input, "answered" => Leanto::Rt.array(run.answered))
  end

  def load_run(text)
    row = JSON.parse(text)
    step = W.decode_step(row.fetch("step"))
    raise "stored step: #{step.a}" if step.is_a?(W::Except::Error)

    W::WorkflowRun.new(step.a, row.fetch("input"), Leanto::Rt.list(row.fetch("answered")))
  end

  def perform(request)
    case request
    in W::Request::LoadPayment[payment_id:]
      W::Response::Payment.new(@payments.find(payment_id))
    in W::Request::ProviderRefund[payment_id:, amount_cents:, idempotency_key:]
      W::Response::Provider.new(@provider.refund(payment_id, amount_cents, idempotency_key))
    in W::Request::RecordRefund[refund_id:, payment_id:, amount_cents:, provider_ref:]
      @payments.record_refund(refund_id:, payment_id:, amount_cents:, provider_ref:)
      W::Response::Recorded.new
    in W::Request::Notify[customer:, message:]
      @mailer.deliver(customer, message)
      W::Response::Notified.new
    end
  end
end
