use api::rt::Nat;
use api::tests::fixtures::small::fixtures::models::{g, h, i};

fn main() {
    for n in ["0", "7", "1180591620717411303424"] {
        let n: Nat = n.parse().unwrap();
        println!("{}", g::api::twice_score(n.clone()));
        println!("{}", h::api::bumped_score(n.clone()));
        println!("{}", i::api::inside(n));
    }
}
