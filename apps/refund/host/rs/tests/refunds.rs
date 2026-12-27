//! The Rust host with a database, a clock, a mailbox and a provider in memory.

use refund::refund::workflow as w;
use refund::rt::Nat;
use refund_host::{Effects, Provider, refund, settle};
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Duration;

struct World {
    payment: w::Payment,
    recorded: HashSet<String>,
    slept: Vec<Duration>,
    mail: Vec<String>,
    database_down: bool,
}

fn world() -> World {
    let payment = w::Payment {
        id: "pay_1".to_string(),
        customer: "cus_1".to_string(),
        amount_cents: Nat::from(5000),
        refunded_cents: Nat::from(1000),
    };
    World { payment, recorded: HashSet::new(), slept: vec![], mail: vec![], database_down: false }
}

impl Effects for World {
    type Error = &'static str;
    fn load_payment(&mut self, id: &str) -> Result<Option<w::Payment>, Self::Error> {
        Ok((id == self.payment.id).then(|| self.payment.clone()))
    }
    fn record_refund(&mut self, refund_id: &str, _: &str, amount_cents: &Nat, _: &str) -> Result<(), Self::Error> {
        if self.database_down {
            return Err("database down");
        }
        if self.recorded.insert(refund_id.to_string()) {
            self.payment.refunded_cents = &self.payment.refunded_cents + amount_cents;
        }
        Ok(())
    }
    fn sleep(&mut self, time: Duration) -> Result<(), Self::Error> {
        self.slept.push(time);
        Ok(())
    }
    fn email(&mut self, customer: &str, message: &str) -> Result<(), Self::Error> {
        self.mail.push(format!("{customer}: {message}"));
        Ok(())
    }
}

/// Refunds once per key. `lost`: for each of the next calls, whether it
/// refunds before its answer is lost.
#[derive(Default)]
struct Memory {
    keys: Vec<String>,
    made: HashMap<String, String>,
    lost: VecDeque<bool>,
}

impl Provider for Memory {
    fn refund(&mut self, _: &str, _: &Nat, key: &str) -> w::ProviderResult {
        self.keys.push(key.to_string());
        let lost = self.lost.pop_front();
        if lost != Some(false) {
            self.made.insert(key.to_string(), format!("pr_{key}"));
        }
        if lost.is_some() { w::ProviderResult::Unavailable } else { w::ProviderResult::Accepted { ref_: self.made[key].clone() } }
    }
    fn find(&mut self, key: &str) -> w::Lookup {
        self.made.get(key).map_or(w::Lookup::Absent, |id| w::Lookup::Found { ref_: id.clone() })
    }
}

fn losing(lost: [bool; 3]) -> Memory {
    Memory { lost: lost.into(), ..Memory::default() }
}

fn request() -> w::RefundRequest {
    w::RefundRequest {
        refund_id: "re_1".to_string(),
        payment_id: "pay_1".to_string(),
        amount_cents: Nat::from(2500),
        reason: "damaged".to_string(),
    }
}

fn refunded() -> Result<w::Outcome, &'static str> {
    Ok(w::Outcome::Refunded { provider_ref: "pr_re_1".to_string() })
}

fn unsettled() -> Result<w::Outcome, &'static str> {
    Ok(w::Outcome::Unsettled { reason: "the provider was unavailable 3 times".to_string() })
}

#[test]
fn retried_then_refunded() {
    let (mut fx, mut p) = (world(), Memory { lost: [false, false].into(), ..Memory::default() });
    assert_eq!(refund(&mut fx, &mut p, request()), refunded());
    assert_eq!(p.keys, ["re_1", "re_1", "re_1"]);
    assert_eq!(fx.slept, [Duration::from_secs(1), Duration::from_secs(2)]);
    assert_eq!(fx.mail, ["cus_1: We refunded 2500 cents of payment pay_1."]);
    assert_eq!(fx.payment.refunded_cents, Nat::from(3500));
}

#[test]
fn every_answer_lost() {
    let (mut fx, mut p) = (world(), losing([true; 3]));
    assert_eq!(refund(&mut fx, &mut p, request()), unsettled());
    assert_eq!(fx.payment.refunded_cents, Nat::from(1000));
    for _ in 0..2 {
        assert_eq!(settle(&mut fx, &mut p, request()), refunded());
        assert_eq!(fx.payment.refunded_cents, Nat::from(3500));
    }
    assert_eq!(p.keys.len(), 3);
}

#[test]
fn never_refunded() {
    let (mut fx, mut p) = (world(), losing([false; 3]));
    assert_eq!(refund(&mut fx, &mut p, request()), unsettled());
    assert_eq!(settle(&mut fx, &mut p, request()), Ok(w::Outcome::Failed { reason: "the provider has no such refund".to_string() }));
    assert_eq!(fx.payment.refunded_cents, Nat::from(1000));
}

#[test]
fn database_down_after_the_refund() {
    let (mut fx, mut p) = (world(), Memory::default());
    fx.database_down = true;
    assert_eq!(refund(&mut fx, &mut p, request()), Err("database down"));
    fx.database_down = false;
    assert_eq!(settle(&mut fx, &mut p, request()), refunded());
    assert_eq!(fx.payment.refunded_cents, Nat::from(3500));
}
