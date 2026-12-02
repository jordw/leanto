//! The scaling benchmarks (Fixtures/Perf.lean) timed in Rust for
//! `bin/test --perf` (port of tests/ts/perf.ts): prints
//! `bench<TAB>n<TAB>seconds per call` for every size in
//! tests/perf/benches.tsv. Built with `cargo run --release --bin perf`.

use fixtures::fixtures::cases::run;
use std::time::{Duration, Instant};

/// Seconds per call: calls repeated for at least 20 ms.
fn sample(w: &str, n: usize) -> f64 {
    let start = Instant::now();
    let mut k = 0u32;
    let mut sink = 0usize;
    while k == 0 || start.elapsed() < Duration::from_millis(20) {
        sink += run(format!("perf.{w}"), n.to_string()).len();
        k += 1;
    }
    if sink == 0 {
        eprintln!("{w}: empty result");
    }
    start.elapsed().as_secs_f64() / f64::from(k)
}

fn median3(w: &str, n: usize) -> f64 {
    let mut xs = [sample(w, n), sample(w, n), sample(w, n)];
    xs.sort_by(f64::total_cmp);
    xs[1]
}

fn main() {
    let path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| format!("{}/../perf/benches.tsv", env!("CARGO_MANIFEST_DIR")));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    for line in text.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let (w, sizes) = line.split_once('\t').expect("bench<TAB>sizes");
        let ns: Vec<usize> = sizes.split_whitespace().map(|s| s.parse().expect("a size")).collect();
        // warm up for 0.3 s at the smallest size
        let t0 = Instant::now();
        while t0.elapsed() < Duration::from_millis(300) {
            sample(w, ns[0]);
        }
        for &n in &ns {
            let t = median3(w, n);
            println!("{w}\t{n}\t{t}");
            if t > 2.0 {
                break;
            }
        }
    }
}
