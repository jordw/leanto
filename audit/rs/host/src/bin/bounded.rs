//! `Nat53`/`Int53` are `u64`/`i64` in the Rust API, with nothing enforcing
//! Lean's bound (`val ≤ 2^53 - 1`, a proof field in Lean). A host value past
//! the bound panics in a debug build ("attempt to add with overflow") and
//! gives a result no Lean value can have in a release build.
use bounded::probe::bounded::{add_i, add_n, neg_i};

fn main() {
    let which = std::env::args().nth(1).unwrap_or_default();
    match which.as_str() {
        "add" => println!("add_n(u64::MAX, 1) = {}", add_n(u64::MAX, 1)),
        "addi" => println!("add_i(i64::MAX, 1) = {}", add_i(i64::MAX, 1)),
        "neg" => println!("neg_i(i64::MIN) = {}", neg_i(i64::MIN)),
        _ => println!("add_n(2^60, 2^60) = {} (Lean: a Nat53 is at most 9007199254740991)", add_n(1 << 60, 1 << 60)),
    }
}
