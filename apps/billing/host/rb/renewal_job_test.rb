# The renewal job's plumbing, with an in-memory store, a scripted gateway and
# a mailer that records what it was asked to send.
require "minitest/autorun"
require_relative "renewal_job"
require_relative "../../gen/rb/billing/calendar"
require_relative "../../gen/rb/billing/sim"

class RenewalJobTest < Minitest::Test
  B = Billing::Account
  Cal = Billing::Calendar
  Sim = Billing::Sim

  class Store
    def initialize = @rows = {}
    def each_id(&) = @rows.keys.each(&)
    def load(id) = @rows.fetch(id)
    def save(a) = @rows[a.id] = a
  end

  # answers charges from a script: true/false per call, then true
  class Gateway
    attr_reader :charges

    def initialize(*script)
      @script = script
      @charges = []
    end

    def charge(id, invoice, cents)
      @charges << [id, invoice, cents]
      @script.empty? ? true : @script.shift
    end
  end

  class Mailer
    attr_reader :sent

    def initialize = @sent = []
    def deliver(id, message) = @sent << [id, message]
  end

  def day(s) = Cal.parse_date(s) || raise("bad date #{s}")

  def setup
    @store = Store.new
    plan = Sim.catalog.find { |p| p.id == "team-m" }
    tax = Sim.tax_rates.find { |t| t.region == "US-OR" }
    result = B.open_account("acct-1", :usd, tax, plan, 4, day("2026-01-31"))
    account, = result.value
    # the first invoice was paid at signup
    account, = B.step(account, B::Event::PaymentSucceeded.new(invoice: 1)).value
    @store.save(account)
  end

  def test_renews_and_charges_once_per_period
    gateway = Gateway.new
    job = RenewalJob.new(store: @store, gateway:, mailer: Mailer.new)
    job.perform(day("2026-02-28"))
    job.perform(day("2026-02-28"))
    assert_equal 1, gateway.charges.length
    a = @store.load("acct-1")
    assert_equal :active, a.sub.status
    assert_equal day("2026-03-31"), a.sub.period.stop
  end

  def test_failed_payments_are_retried_then_recovered
    gateway = Gateway.new(false, false, true)
    mailer = Mailer.new
    job = RenewalJob.new(store: @store, gateway:, mailer:)
    job.perform(day("2026-02-28"))
    assert_equal :past_due, @store.load("acct-1").sub.status
    job.perform(day("2026-03-03"))
    assert_equal :past_due, @store.load("acct-1").sub.status
    job.perform(day("2026-03-08"))
    assert_equal :active, @store.load("acct-1").sub.status
    assert_equal 3, gateway.charges.length
    assert_equal 2, mailer.sent.count { |_, m| m.include?("failed") }
  end

  def test_four_failures_cancel
    gateway = Gateway.new(false, false, false, false)
    mailer = Mailer.new
    job = RenewalJob.new(store: @store, gateway:, mailer:)
    %w[2026-02-28 2026-03-03 2026-03-08 2026-03-15].each { |d| job.perform(day(d)) }
    assert_equal :canceled, @store.load("acct-1").sub.status
    assert(mailer.sent.any? { |_, m| m.include?("canceled") })
  end
end
