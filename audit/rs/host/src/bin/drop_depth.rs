//! A host builds a long `Chain` with the generated `build` (a loop) and lets
//! it go out of scope: the compiler-generated recursive `Drop` of
//! `Box<Chain>` overflows the stack. Lean frees such a value without
//! recursion.
use deep::probe::deep::{build, Chain};
use deep::rt::Nat;

fn main() {
    let n: u64 = std::env::args().nth(1).map_or(1_000_000, |s| s.parse().unwrap());
    let c = build(Nat::from(n), Chain::Nil);
    println!("built a chain of {n}");
    drop(c);
    println!("dropped");
}
