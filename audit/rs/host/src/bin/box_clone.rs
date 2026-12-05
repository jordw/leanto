//! Probe/BoxClone.lean at n and 2n: Lean is linear in both.
use boxclone::probe::box_clone::{run1, run2};
use boxclone::rt::Nat;
use std::time::Instant;

fn main() {
    let n: u64 = std::env::args().nth(1).map_or(5_000, |s| s.parse().unwrap());
    for (name, f) in [("run1 countLinks", run1 as fn(Nat) -> Nat), ("run2 keepAndCount", run2)] {
        let t = Instant::now();
        std::hint::black_box(f(Nat::from(n)));
        let a = t.elapsed().as_secs_f64();
        let t = Instant::now();
        std::hint::black_box(f(Nat::from(2 * n)));
        let b = t.elapsed().as_secs_f64();
        println!("{name:18} n={n}: {a:.4}s  2n: {b:.4}s  ratio {:.1}", b / a.max(1e-9));
    }
}
