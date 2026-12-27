# The Ruby host with an in-memory job table, payments table, provider,
# mailer and scheduler.
require "minitest/autorun"
require_relative "refund_jobs"

class RefundJobsTest < Minitest::Test
  W = Refund::Workflow
  PR = W::ProviderResult

  class Payments
    attr_reader :rows

    def initialize
      @recorded = []
      @rows = { "pay_1" => W::Payment.new("pay_1", "cus_1", 5000, 1000) }
    end

    def find(id) = @rows[id]

    def record_refund(refund_id:, payment_id:, amount_cents:, provider_ref:)
      return if @recorded.include?(refund_id)
      raise "no #{payment_id} for #{refund_id}/#{provider_ref}" unless @rows.key?(payment_id)
      @recorded << refund_id
      @rows[payment_id] = @rows[payment_id].with(refunded_cents: @rows[payment_id].refunded_cents + amount_cents)
    end
  end

  # answers from a script, then accepted; remembers the keys it was called with
  class Provider
    attr_reader :keys, :made

    def initialize(*script)
      @script = script
      @keys = []
      @made = {}
    end

    def refund(_payment_id, _amount_cents, key)
      @keys << key
      @script.shift || PR::Accepted.new(@made[key] = "pr_#{key}")
    end

    def find(key) = @made.key?(key) ? W::Lookup::Found.new(@made[key]) : W::Lookup::Absent.new
  end

  class Timers
    attr_reader :pending

    def initialize = @pending = []
    def schedule(id, ms) = @pending << [id, ms]
  end

  def setup
    @store = {}
    @payments = Payments.new
    @mail = []
    mailer = Object.new
    mail = @mail
    mailer.define_singleton_method(:deliver) { |c, m| mail << "#{c}: #{m}" }
    @timers = Timers.new
    @provider = Provider.new(PR::Unavailable.new, PR::Unavailable.new)
    @jobs = RefundJobs.new(store: @store, payments: @payments, provider: @provider, mailer:, timers: @timers)
  end

  def request(id, cents) = W::RefundRequest.new(id, "pay_1", cents, "damaged")

  def test_resumes_from_stored_state_after_each_timer
    assert_nil @jobs.submit("job_1", request("re_1", 2500))
    assert_equal [["job_1", 1000]], @timers.pending
    # what a later process sees: only bytes
    assert_instance_of String, @store["job_1"]["state"]
    assert_equal W::Waiting::Backoff.new(0), Marshal.load(@store["job_1"]["state"]).waiting
    assert_nil @jobs.fire("job_1")
    assert_equal [["job_1", 1000], ["job_1", 2000]], @timers.pending
    assert_equal W::Outcome::Refunded.new("pr_re_1"), @jobs.fire("job_1")
    assert_equal %w[re_1 re_1 re_1], @provider.keys
    assert_equal 3500, @payments.rows["pay_1"].refunded_cents
    assert_equal ["cus_1: We refunded 2500 cents of payment pay_1."], @mail
    assert_nil @store["job_1"]["state"]
    assert_equal W::Outcome::Refunded.new("pr_re_1"), Marshal.load(@store["job_1"]["outcome"])
  end

  def test_settled_later
    @provider = Provider.new(*Array.new(3) { PR::Unavailable.new })
    mail = @mail
    mailer = Object.new.tap { |m| m.define_singleton_method(:deliver) { |c, t| mail << "#{c}: #{t}" } }
    @jobs = RefundJobs.new(store: @store, payments: @payments, provider: @provider, mailer:, timers: @timers)
    r = request("re_1", 2500)
    @jobs.submit("job_1", r)
    @jobs.fire("job_1")
    assert_equal W::Outcome::Unsettled.new("the provider was unavailable 3 times"), @jobs.fire("job_1")
    assert_equal W::Outcome::Failed.new("the provider has no such refund"), @jobs.settle("job_1", r)
    # the provider had made it, and only its answers were lost
    @provider.made["re_1"] = "pr_1"
    2.times do
      assert_equal W::Outcome::Refunded.new("pr_1"), @jobs.settle("job_1", r)
      assert_equal 3500, @payments.rows["pay_1"].refunded_cents
    end
  end

  def test_rejects_more_than_is_left
    assert_equal W::Outcome::Rejected.new("at most 4000 cents of payment pay_1 can be refunded"),
                 @jobs.submit("job_2", request("re_2", 4500))
    assert_empty @provider.keys
  end

  def test_declined
    @provider = Provider.new(PR::Declined.new("card expired"))
    @jobs = RefundJobs.new(store: @store, payments: @payments, provider: @provider, mailer: Object.new.tap { |m|
      m.define_singleton_method(:deliver) { |_c, _m| nil }
    }, timers: @timers)
    assert_equal W::Outcome::Rejected.new("the provider declined: card expired"), @jobs.submit("job_3", request("re_3", 100))
  end
end
