//! Replays every suite of Fixtures.Replay (Fixtures/Replay/*.lean): each case
//! runs in the generated code and must give the string Lean gave
//! (tests/vectors/replay.json, from tests/vectors/Replay.lean).

use fixtures::fixtures::replay::all::suites;
use leanto_rs_tests::vectors;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn every_case_gives_leans_result() {
    let v = vectors("replay.json");
    let rows: Vec<(&str, &str, &str)> = v
        .as_array()
        .unwrap()
        .iter()
        .map(|r| (r["suite"].as_str().unwrap(), r["case"].as_str().unwrap(), r["result"].as_str().unwrap()))
        .collect();
    let mut names: Vec<&str> = Vec::new();
    for r in &rows {
        if !names.contains(&r.0) {
            names.push(r.0);
        }
    }
    let all = suites();
    assert_eq!(all.iter().map(|s| s.name.as_str()).collect::<Vec<_>>(), names);
    let mut failures = Vec::new();
    for suite in &all {
        let want: Vec<_> = rows.iter().filter(|r| r.0 == suite.name).collect();
        for (i, c) in suite.cases.iter().enumerate() {
            let got = catch_unwind(AssertUnwindSafe(|| (c.run)(())))
                .unwrap_or_else(|e| format!("panicked: {:?}", e.downcast_ref::<String>()));
            match want.get(i) {
                Some(w) if w.1 == c.name && w.2 == got => {}
                Some(w) => failures.push(format!("{}/{}: got {got}; Lean: {} = {}", suite.name, c.name, w.1, w.2)),
                None => failures.push(format!("{}/{}: got {got}; Lean: no case", suite.name, c.name)),
            }
        }
        if suite.cases.len() != want.len() {
            failures.push(format!("{}: {} cases, Lean has {}", suite.name, suite.cases.len(), want.len()));
        }
    }
    assert_eq!(failures, Vec::<String>::new());
}
