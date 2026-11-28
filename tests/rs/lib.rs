//! Helpers shared by the tests in `tests/`.

use fixtures::rt::{Int, List, Nat};
use serde_json::Value;

/// A `Nat` from decimal digits (the JSON encoding, plan.md §3.5).
pub fn nat(s: &str) -> Nat {
    s.parse().expect("a decimal natural number")
}

pub fn int(s: &str) -> Int {
    s.parse().expect("a decimal integer")
}

/// `[n, …]` as a `List<Nat>`.
pub fn nats(xs: &[u64]) -> List<Nat> {
    xs.iter().map(|&x| Nat::from(x)).collect()
}

/// A conformance vector file from `tests/vectors`.
pub fn vectors(name: &str) -> Value {
    let path = format!("{}/../vectors/{name}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    serde_json::from_str(&text).expect("valid JSON")
}

/// A JSON string field.
pub fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key]
        .as_str()
        .unwrap_or_else(|| panic!("missing string field {key}"))
}
