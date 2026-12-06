//! Conformance: every seeded simulation in vectors/billing.json, computed by
//! Lean, must come out the same from the generated Rust.
use billing::billing::sim::{run_summary, simulate};
use billing::rt::Nat;

#[test]
fn simulated_runs_match_lean() {
    let data = std::fs::read_to_string("../../vectors/billing.json").unwrap();
    let vectors: serde_json::Value = serde_json::from_str(&data).unwrap();
    for v in vectors.as_array().unwrap() {
        let s = |k: &str| v[k].as_str().unwrap().to_string();
        let seed: u64 = s("seed").parse().unwrap();
        let fail_pct = Nat::from(s("failPct").parse::<u64>().unwrap());
        let steps = Nat::from(s("steps").parse::<u64>().unwrap());
        let got = run_summary(simulate(seed, &fail_pct, steps));
        assert_eq!(got, s("summary"), "seed {}, {} steps", s("seed"), s("steps"));
    }
}
