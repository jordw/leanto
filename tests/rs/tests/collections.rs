//! Std.HashMap and Array library functions (Fixtures/Collections.lean): the
//! maps as host code sees them. Their results are checked in every language
//! by Fixtures/Replay/Collections.lean (tests/replay.rs).

use fixtures::fixtures::collections::{edit, of_pairs, tally};
use fixtures::rt::{List, Nat};

#[test]
fn host_lookups_compare_keys_by_value_and_updates_never_modify_their_argument() {
    let n = Nat::from;
    assert_eq!(tally(List::from(["x".to_string()])).get_opt(&"x".to_string()), Some(n(1u64)));
    assert_eq!(of_pairs(List::from([(n(5u64), n(1u64))])).get_opt(&"5".parse().unwrap()), Some(n(1u64)));
    let m = of_pairs(List::from([(n(1u64), n(1u64)), (n(2u64), n(2u64))]));
    let _ = edit(m.clone());
    assert_eq!(m.len(), 2);
    assert_eq!(m.get_opt(&n(1u64)), Some(n(1u64)));
}
