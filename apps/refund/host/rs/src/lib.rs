//! The Rust side of the refund workflow: it performs the requests that the
//! generated code (gen/rs) makes. Every rule is generated.

use refund::refund::workflow as w;
use refund::rt::Nat;
use std::time::Duration;

/// The database, the clock and email. An error stops the run: its outcome
/// isn't known then, so [`settle`] it later, as an unsettled one.
pub trait Effects {
    type Error;
    fn load_payment(&mut self, id: &str) -> Result<Option<w::Payment>, Self::Error>;
    /// The refund and the payment's refunded cents, in one transaction, once
    /// per `refund_id`: again, it changes nothing.
    fn record_refund(&mut self, refund_id: &str, payment_id: &str, amount_cents: &Nat, provider_ref: &str) -> Result<(), Self::Error>;
    fn sleep(&mut self, time: Duration) -> Result<(), Self::Error>;
    fn email(&mut self, customer: &str, message: &str) -> Result<(), Self::Error>;
}

/// The payment provider. It has no errors: what isn't an answer (a timeout,
/// 5xx, 409, 429) is `Unavailable`.
pub trait Provider {
    fn refund(&mut self, payment_id: &str, amount_cents: &Nat, idempotency_key: &str) -> w::ProviderResult;
    /// `Absent` only if the provider answered that it has no refund with this key.
    fn find(&mut self, idempotency_key: &str) -> w::Lookup;
}

/// Runs a refund to its end. If that is `Unsettled`, keep the request, hold
/// other refunds of the payment, and [`settle`] it later.
pub fn refund<E: Effects>(fx: &mut E, provider: &mut impl Provider, request: w::RefundRequest) -> Result<w::Outcome, E::Error> {
    run(fx, provider, w::start(request))
}

/// Settles an unsettled refund, once no call for it can still be under way.
/// It may be unsettled again: try later.
pub fn settle<E: Effects>(fx: &mut E, provider: &mut impl Provider, request: w::RefundRequest) -> Result<w::Outcome, E::Error> {
    run(fx, provider, w::reconcile(request))
}

type Step = w::Step<w::State, w::Request, w::Outcome>;

fn run<E: Effects>(fx: &mut E, provider: &mut impl Provider, mut step: Step) -> Result<w::Outcome, E::Error> {
    loop {
        match step {
            w::Step::Done { result } => return Ok(result),
            w::Step::Await { state, request } => step = w::resume(state, &perform(fx, provider, request)?),
        }
    }
}

fn perform<E: Effects>(fx: &mut E, provider: &mut impl Provider, request: w::Request) -> Result<w::Response, E::Error> {
    Ok(match request {
        w::Request::LoadPayment { payment_id } => w::Response::Payment { payment: fx.load_payment(&payment_id)? },
        w::Request::ProviderRefund { payment_id, amount_cents, idempotency_key } => {
            w::Response::Provider { result: provider.refund(&payment_id, &amount_cents, &idempotency_key) }
        }
        w::Request::FindRefund { idempotency_key } => w::Response::Lookup { result: provider.find(&idempotency_key) },
        w::Request::Sleep { ms } => {
            fx.sleep(Duration::from_millis(ms.to_u64().expect("a wait of less than 2^64 ms")))?;
            w::Response::TimerFired
        }
        w::Request::RecordRefund { refund_id, payment_id, amount_cents, provider_ref } => {
            fx.record_refund(&refund_id, &payment_id, &amount_cents, &provider_ref)?;
            w::Response::Recorded
        }
        w::Request::Notify { customer, message } => {
            fx.email(&customer, &message)?;
            w::Response::Notified
        }
    })
}
