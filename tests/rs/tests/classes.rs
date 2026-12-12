//! Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
//! host code passes a dictionary of its own to a generic function. The
//! functions' results on Lean values are Lean's, replayed in every language
//! (Fixtures/Replay/Classes.lean).

use std::sync::Arc;

use fixtures::fixtures::classes::count_eq;
use fixtures::lean::BEq;
use fixtures::rt::{List, Nat};

#[test]
fn host_code_passes_the_beq_dictionary_itself() {
    let inst = BEq {
        beq: Arc::new(|a: String, b: String| a == b),
    };
    let xs = List::from(["x", "y", "x"].map(String::from));
    assert_eq!(count_eq(&inst, "x".to_string(), xs), Nat::from(2));
}
