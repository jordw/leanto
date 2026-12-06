//! Observed-remove set (Examples/ORSet.lean; port of tests/ts/orset.test.ts):
//! replicas, their operations and merges are generated from Lean. Every run
//! must end with the replica states Lean computed (tests/vectors/orset.json,
//! from tests/vectors/ORSet.lean).

use fixtures::examples::or_set::{Op, run, state_contains, state_elements};
use fixtures::rt::List;
use leanto_rs_tests::{nat, s, vectors};
use serde_json::{Value, json};

fn op(o: &Value) -> Op {
    match s(o, "op") {
        "add" => Op::Add { replica: nat(s(o, "replica")), elem: s(o, "elem").to_string() },
        "remove" => Op::Remove { replica: nat(s(o, "replica")), elem: s(o, "elem").to_string() },
        _ => Op::Merge { dst: nat(s(o, "dst")), src: nat(s(o, "src")) },
    }
}

fn sorted(v: &Value) -> Vec<String> {
    let mut out: Vec<String> = v.as_array().unwrap().iter().map(|e| e.as_str().unwrap().to_string()).collect();
    out.sort();
    out
}

#[test]
fn generated_or_set_reproduces_every_lean_run() {
    let runs = vectors("orset.json");
    let runs = runs.as_array().unwrap();
    assert_eq!(runs.len(), 120);
    for (k, r) in runs.iter().enumerate() {
        let ops: List<Op> = r["ops"].as_array().unwrap().iter().map(op).collect();
        let rs = run(&nat(s(r, "n")), ops);
        let want = r["replicas"].as_array().unwrap();
        assert_eq!(rs.len(), want.len(), "run {k}");
        for (i, (x, w)) in rs.iter().zip(want).enumerate() {
            let mut elements: Vec<String> = state_elements(&x.state.clone()).keys().cloned().collect();
            elements.sort();
            let actual = json!({
                "elements": elements, "clock": x.clock.to_string(),
                "adds": x.state.adds.len().to_string(), "removed": x.state.removed.len().to_string(),
            });
            let expected = json!({
                "elements": sorted(&w["elements"]), "clock": w["clock"], "adds": w["adds"], "removed": w["removed"],
            });
            assert_eq!(actual, expected, "run {k} replica {i}");
            for e in ["a", "b", "c", "d", "", "é", "𝄞"] {
                let has = w["elements"].as_array().unwrap().iter().any(|v| v == e);
                assert_eq!(state_contains(&x.state.clone(), e.to_string()), has, "run {k} replica {i} {e:?}");
            }
        }
    }
}
