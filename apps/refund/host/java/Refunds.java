import java.math.BigInteger;
import java.time.Duration;
import refund.Workflow;
import refund.Workflow.Lookup;
import refund.Workflow.Outcome;
import refund.Workflow.Payment;
import refund.Workflow.ProviderResult;
import refund.Workflow.RefundRequest;
import refund.Workflow.Request;
import refund.Workflow.Response;
import refund.Workflow.State;
import refund.Workflow.Step;

/**
 * The Java side of the refund workflow: it performs the requests that the generated code (gen/java) makes. Every rule is
 * generated. An exception from an effect stops the run: its outcome isn't known then, so {@link #settle} it later, as an
 * unsettled one.
 */
public final class Refunds {
  /** The database, the clock and email. */
  public interface Effects {
    /** The payment, or null if there is none. */
    Payment loadPayment(String id);

    /** The refund and the payment's refunded cents, in one transaction, once per refund: again, it changes nothing. */
    void recordRefund(Request.RecordRefund refund);

    void sleep(Duration time);

    void email(String customer, String message);
  }

  /** The payment provider. It doesn't throw: what isn't an answer (a timeout, 5xx, 409, 429) is {@code Unavailable}. */
  public interface Provider {
    ProviderResult refund(String paymentId, BigInteger amountCents, String idempotencyKey);

    /** {@code Absent} only if the provider answered that it has no refund with this key. */
    Lookup find(String idempotencyKey);
  }

  private final Effects effects;
  private final Provider provider;

  public Refunds(Effects effects, Provider provider) {
    this.effects = effects;
    this.provider = provider;
  }

  /** Runs a refund to its end. If that is {@code Unsettled}, keep the request, hold other refunds of the payment, and settle it later. */
  public Outcome refund(RefundRequest request) {
    return run(Workflow.start(request));
  }

  /** Settles an unsettled refund, once no call for it can still be under way. It may be unsettled again: try later. */
  public Outcome settle(RefundRequest request) {
    return run(Workflow.reconcile(request));
  }

  private Outcome run(Step<State, Request, Outcome> step) {
    while (true) {
      switch (step) {
        case Step.Done<State, Request, Outcome>(var result) -> {
          return result;
        }
        case Step.Await<State, Request, Outcome>(var state, var request) -> step = Workflow.resume(state, perform(request));
      }
    }
  }

  private Response perform(Request request) {
    return switch (request) {
      case Request.LoadPayment(var id) -> new Response.Payment(effects.loadPayment(id));
      case Request.ProviderRefund(var id, var cents, var key) -> new Response.Provider(provider.refund(id, cents, key));
      case Request.FindRefund(var key) -> new Response.Lookup(provider.find(key));
      case Request.Sleep(var ms) -> {
        effects.sleep(Duration.ofMillis(ms.longValueExact()));
        yield new Response.TimerFired();
      }
      case Request.RecordRefund refund -> {
        effects.recordRefund(refund);
        yield new Response.Recorded();
      }
      case Request.Notify(var customer, var message) -> {
        effects.email(customer, message);
        yield new Response.Notified();
      }
    };
  }
}
