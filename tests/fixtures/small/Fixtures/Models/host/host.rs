use api::rt::Nat;
use api::tests::fixtures::small::fixtures::models::a::api::{bumped, score};
use api::tests::fixtures::small::fixtures::models::b::api::{total, Decision};

fn main() {
    // One Decision type, from B's API, passed into A's API.
    let d = Decision {
        amount: Nat::from(7),
        votes: vec![Nat::from(1), Nat::from(2), Nat::from(3)].into(),
    };
    println!("{}", score(&d));
    println!("{}", total(&d));
    println!("{}", bumped(&d).amount);
}
