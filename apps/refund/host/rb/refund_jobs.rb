# The Ruby side of the refund workflow, as a Rails app would run it: each
# refund is a job row holding the workflow's state, so a timer can resume it
# in another process, hours later. Requests that can be answered at once are;
# a `sleep` schedules a timer and returns. Every rule is in the generated code
# (gen/rb); this file performs effects and stores states.
#
# A state is stored with Marshal, which is only for data that nobody else can
# write: here, the app's own job table.
require_relative "../../gen/rb/refund/workflow"

class RefundJobs
  W = Refund::Workflow
  Step = W::Step

  # store: id → row (a Hash: "state", "outcome", each nil or marshalled);
  # payments: #find(id) → Payment or nil, #record_refund(refund_id:,
  # payment_id:, amount_cents:, provider_ref:), once per refund_id; provider: #refund(payment_id,
  # amount_cents, idempotency_key) → ProviderResult, #find(idempotency_key)
  # → Lookup; mailer:
  # #deliver(customer, message); timers: #schedule(id, ms)
  def initialize(store:, payments:, provider:, mailer:, timers:)
    @store = store
    @payments = payments
    @provider = provider
    @mailer = mailer
    @timers = timers
  end

  # Start a refund; its outcome, or nil while a timer is pending. After an
  # `Unsettled` one, hold other refunds of the payment, and #settle it later.
  def submit(id, request)
    drive(id, W.start(request))
  end

  # Settle a refund that was unsettled, once no call for it can still be under
  # way. It may be unsettled again: try later.
  def settle(id, request)
    drive(id, W.reconcile(request))
  end

  # A timer of job `id` fired (the scheduler calls this): resume from the
  # stored state.
  def fire(id)
    state = Marshal.load(@store.fetch(id).fetch("state"))
    drive(id, W.resume(state, W::Response::TimerFired.new))
  end

  private

  def drive(id, step)
    loop do
      case step
      in Step::Done[result:]
        @store[id] = { "state" => nil, "outcome" => Marshal.dump(result) }
        return result
      in Step::Await[state:, request: W::Request::Sleep[ms:]]
        @store[id] = { "state" => Marshal.dump(state), "outcome" => nil }
        @timers.schedule(id, ms)
        return nil
      in Step::Await[state:, request:]
        step = W.resume(state, perform(request))
      end
    end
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
    in W::Request::FindRefund[idempotency_key:]
      W::Response::Lookup.new(@provider.find(idempotency_key))
    in W::Request::Notify[customer:, message:]
      @mailer.deliver(customer, message)
      W::Response::Notified.new
    end
  end
end
