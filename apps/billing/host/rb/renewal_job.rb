# The Ruby side of a billing app: a nightly job, as a Rails app would run it
# (ActiveJob, Sidekiq), around the generated code (gen/rb). It tells every
# account what day it is, performs the charges the generated code asks for
# through the payment gateway, reports each outcome back, and mails the
# customer whatever the generated code says to. Every rule is generated.
require_relative "../../gen/rb/billing"

class RenewalJob
  B = Billing

  # store: #each_id, #load(id), #save(account); gateway: #charge(account_id,
  # invoice, cents) → true/false; mailer: #deliver(account_id, message)
  def initialize(store:, gateway:, mailer:)
    @store = store
    @gateway = gateway
    @mailer = mailer
  end

  def perform(today)
    @store.each_id { |id| renew(id, today) }
  end

  private

  def renew(id, today)
    account, actions = apply(@store.load(id), B::Event::Advance.new(today))
    # the generated lists are linked (nil is empty): the job works on an array
    actions = actions.to_a
    until actions.empty?
      action, *actions = actions
      case action
      in B::Action::Charge[invoice:, amount:]
        paid = @gateway.charge(account.id, invoice, amount)
        event = paid ? B::Event::PaymentSucceeded.new(invoice) : B::Event::PaymentFailed.new(invoice)
        account, more = apply(account, event)
        actions += more.to_a
      in B::Action::Notify[message:]
        @mailer.deliver(account.id, message)
      end
    end
    @store.save(account)
  end

  def apply(account, event)
    case B.step(account, event)
    in Leanto::Result::Except::Ok[a: [account, actions]] then [account, actions]
    in Leanto::Result::Except::Error[a: error] then raise ArgumentError, "#{account.id}: #{error}"
    end
  end
end
