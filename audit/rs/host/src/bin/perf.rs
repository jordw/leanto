//! Times each Probe.Perf function at n and 2n (release build). A ratio near 2
//! is linear (as in Lean); near 4 is quadratic.
use perf::probe::perf as p;
use perf::rt::Nat;
use std::time::Instant;

fn time(f: fn(Nat) -> Nat, n: u64) -> f64 {
    let t = Instant::now();
    std::hint::black_box(f(Nat::from(n)));
    t.elapsed().as_secs_f64()
}

fn main() {
    let n: u64 = std::env::args().nth(1).map_or(20_000, |s| s.parse().unwrap());
    let cases: [(&str, fn(Nat) -> Nat); 8] = [
        ("setBangLoop", p::set_bang_loop),
        ("setBangRecSum", p::set_bang_rec_sum),
        ("setProofLoop", p::set_proof_loop),
        ("bufLoop", p::buf_loop),
        ("strLenLoop", p::str_len_loop),
        ("sumListN", p::sum_list_n),
        ("nestedPush", p::nested_push),
        ("fieldSetLoop", p::field_set_loop),
    ];
    for (name, f) in cases {
        let a = time(f, n);
        let b = time(f, 2 * n);
        println!("{name:14} n={n:<7} {a:9.4}s  2n {b:9.4}s  ratio {:.1}", b / a.max(1e-9));
    }
}
