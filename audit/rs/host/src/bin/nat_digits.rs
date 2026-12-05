//! Decoding a `Nat` from a long digit string (untrusted JSON): time per size.
use deep::rt::nat_codec;
use std::time::Instant;

fn main() {
    for n in [50_000usize, 100_000, 200_000, 400_000] {
        let text = format!("\"{}\"", "9".repeat(n));
        let t = Instant::now();
        let v = nat_codec().decode(&text).unwrap();
        let d = t.elapsed().as_secs_f64();
        let t2 = Instant::now();
        let s = v.to_string();
        println!("{n:7} digits: decode {d:.3}s, to_string {:.3}s ({} digits)", t2.elapsed().as_secs_f64(), s.len());
    }
}
