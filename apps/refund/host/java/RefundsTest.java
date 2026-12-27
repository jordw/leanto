import java.math.BigInteger;
import java.time.Duration;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import refund.Workflow.Lookup;
import refund.Workflow.Outcome;
import refund.Workflow.Payment;
import refund.Workflow.ProviderResult;
import refund.Workflow.RefundRequest;
import refund.Workflow.Request;

/** The Java host with a database, a clock, a mailbox and a provider in memory. Run by apps/refund/run.sh. */
public final class RefundsTest {
  static final class World implements Refunds.Effects, Refunds.Provider {
    Payment payment = new Payment("pay_1", "cus_1", BigInteger.valueOf(5000), BigInteger.valueOf(1000));
    final Set<String> recorded = new HashSet<>();
    final List<Duration> slept = new ArrayList<>();
    final List<String> mail = new ArrayList<>();
    final List<String> keys = new ArrayList<>();
    final Map<String, String> made = new HashMap<>();
    /** For each of the next calls, whether it refunds before its answer is lost. */
    final Deque<Boolean> lost = new ArrayDeque<>();
    boolean databaseDown;

    @Override public Payment loadPayment(String id) {
      return id.equals(payment.id()) ? payment : null;
    }

    @Override public void recordRefund(Request.RecordRefund r) {
      if (databaseDown) throw new IllegalStateException("database down");
      if (recorded.add(r.refundId()))
        payment = new Payment(payment.id(), payment.customer(), payment.amountCents(), payment.refundedCents().add(r.amountCents()));
    }

    @Override public void sleep(Duration time) {
      slept.add(time);
    }

    @Override public void email(String customer, String message) {
      mail.add(customer + ": " + message);
    }

    @Override public ProviderResult refund(String paymentId, BigInteger amountCents, String key) {
      keys.add(key);
      boolean answers = lost.isEmpty();
      if (answers || lost.pop()) made.putIfAbsent(key, "pr_" + key);
      return answers ? new ProviderResult.Accepted(made.get(key)) : new ProviderResult.Unavailable();
    }

    @Override public Lookup find(String key) {
      return made.containsKey(key) ? new Lookup.Found(made.get(key)) : new Lookup.Absent();
    }
  }

  static RefundRequest request(long cents) {
    return new RefundRequest("re_1", "pay_1", BigInteger.valueOf(cents), "damaged");
  }

  static void same(Object want, Object got) {
    if (!want.equals(got)) throw new AssertionError("got " + got + ", want " + want);
  }

  static void refunded(long want, World w) {
    same(BigInteger.valueOf(want), w.payment.refundedCents());
  }

  static void retriedThenRefunded() {
    var w = new World();
    w.lost.addAll(List.of(false, false));
    same(new Outcome.Refunded("pr_re_1"), new Refunds(w, w).refund(request(2500)));
    same(List.of("re_1", "re_1", "re_1"), w.keys);
    same(List.of(Duration.ofSeconds(1), Duration.ofSeconds(2)), w.slept);
    same(List.of("cus_1: We refunded 2500 cents of payment pay_1."), w.mail);
    refunded(3500, w);
  }

  static void everyAnswerLost() {
    var w = new World();
    var host = new Refunds(w, w);
    w.lost.addAll(List.of(true, true, true));
    same(new Outcome.Unsettled("the provider was unavailable 3 times"), host.refund(request(2500)));
    refunded(1000, w);
    for (int again = 0; again < 2; again++) {
      same(new Outcome.Refunded("pr_re_1"), host.settle(request(2500)));
      refunded(3500, w);
    }
    same(3, w.keys.size());
  }

  static void neverRefunded() {
    var w = new World();
    var host = new Refunds(w, w);
    w.lost.addAll(List.of(false, false, false));
    same(new Outcome.Unsettled("the provider was unavailable 3 times"), host.refund(request(2500)));
    same(new Outcome.Failed("the provider has no such refund"), host.settle(request(2500)));
    refunded(1000, w);
  }

  static void databaseDownAfterTheRefund() {
    var w = new World();
    var host = new Refunds(w, w);
    w.databaseDown = true;
    boolean threw = false;
    try {
      host.refund(request(2500));
    } catch (IllegalStateException e) {
      threw = true;
    }
    same(true, threw);
    w.databaseDown = false;
    same(new Outcome.Refunded("pr_re_1"), host.settle(request(2500)));
    refunded(3500, w);
  }

  public static void main(String[] args) {
    List<Runnable> tests = List.of(RefundsTest::retriedThenRefunded, RefundsTest::everyAnswerLost, RefundsTest::neverRefunded,
        RefundsTest::databaseDownAfterTheRefund);
    tests.forEach(Runnable::run);
    System.out.println("host: " + tests.size() + " tests passed");
  }
}
