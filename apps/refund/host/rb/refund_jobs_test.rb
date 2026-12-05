# The Ruby host with an in-memory job table, payments table, provider,
# mailer and scheduler. With REFUND_TRACES set (run.sh), the jobs' traces are
# written there for `leanto replay`.
require "minitest/autorun"
require "fileutils"
require_relative "refund_jobs"

class RefundJobsTest < Minitest::Test
  W = Refund::Workflow
  PR = W::ProviderResult

  class Payments
    attr_reader :rows

    def initialize = @rows = { "pay_1" => W::Payment.new(id: "pay_1", customer: "cus_1", amount_cents: 5000, refunded_cents: 1000) }
    def find(id) = @rows[id]

    def record_refund(refund_id:, payment_id:, amount_cents:, provider_ref:)
      raise "no #{payment_id} for #{refund_id}/#{provider_ref}" unless @rows.key?(payment_id)
      @rows[payment_id] = @rows[payment_id].with(refunded_cents: @rows[payment_id].refunded_cents + amount_cents)
    end
  end

  # answers from a script, then accepted; remembers the keys it was called with
  class Provider
    attr_reader :keys

    def initialize(*script)
      @script = script
      @keys = []
    end

    def refund(_payment_id, _amount_cents, key)
      @keys << key
      @script.shift || PR::Accepted.new(ref: "pr_#{key}")
    end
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

  def request(id, cents) = W::RefundRequest.new(refund_id: id, payment_id: "pay_1", amount_cents: cents, reason: "damaged")

  def save(name, id)
    dir = ENV["REFUND_TRACES"] or return
    FileUtils.mkdir_p(dir)
    File.write(File.join(dir, "rb-#{name}.json"), @jobs.trace(id))
  end

  def test_resumes_from_stored_state_after_each_timer
    assert_nil @jobs.submit("job_1", request("re_1", 2500))
    assert_equal [["job_1", 1000]], @timers.pending
    # what a later process sees: only JSON
    state = JSON.parse(@store["job_1"]["state"])
    assert_equal({ "tag" => "backoff", "attempt" => "0" }, state["waiting"])
    assert_nil @jobs.fire("job_1")
    assert_equal [["job_1", 1000], ["job_1", 2000]], @timers.pending
    assert_equal W::Outcome::Refunded.new(provider_ref: "pr_re_1"), @jobs.fire("job_1")
    assert_equal %w[re_1 re_1 re_1], @provider.keys
    assert_equal 3500, @payments.rows["pay_1"].refunded_cents
    assert_equal ["cus_1: We refunded 2500 cents of payment pay_1."], @mail
    assert_equal '{"tag":"refunded","providerRef":"pr_re_1"}', @store["job_1"]["outcome"]
    save("retried", "job_1")
  end

  def test_rejects_more_than_is_left
    assert_equal W::Outcome::Rejected.new(reason: "at most 4000 cents of payment pay_1 can be refunded"),
                 @jobs.submit("job_2", request("re_2", 4500))
    assert_empty @provider.keys
    save("too-much", "job_2")
  end

  def test_declined
    @provider = Provider.new(PR::Declined.new(reason: "card expired"))
    @jobs = RefundJobs.new(store: @store, payments: @payments, provider: @provider, mailer: Object.new.tap { |m|
      m.define_singleton_method(:deliver) { |_c, _m| nil }
    }, timers: @timers)
    assert_equal W::Outcome::Rejected.new(reason: "the provider declined: card expired"), @jobs.submit("job_3", request("re_3", 100))
    save("declined", "job_3")
  end
end
