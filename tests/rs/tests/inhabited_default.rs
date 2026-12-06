//! Fixtures/InhabitedDefault.lean (samples/Rust friction 3): every Lean
//! `Inhabited` instance, derived or hand-written, gives the Rust type a
//! `Default` whose value is Lean's `default`. Expected values are Lean's
//! encodings (tests/vectors/inhabiteddefault.json, from
//! tests/vectors/InhabitedDefault.lean).

use fixtures::fixtures::inhabited_default::{
    derived_next, literal_next, mode_level, Derived, Literal, Mode, Room, Status,
};
use leanto_rs_tests::vectors;

#[test]
fn every_inhabited_is_default() {
    let v = vectors("inhabiteddefault.json");
    let want = |k: &str| v[k].as_str().unwrap().to_string();
    assert_eq!(Derived::default().to_json(), want("derived"));
    assert_eq!(Literal::default().to_json(), want("literal"));
    assert_eq!(Mode::default().to_json(), want("mode"));
    assert_eq!(Room::default().to_json(), want("room"));
    assert_eq!(Status::default().to_json(), want("status"));
}

#[test]
fn defaults_flow_through_functions() {
    // `std::mem::take` needs `Default` (the friction log's service pattern)
    let mut held = Literal::default();
    let taken = std::mem::take(&mut held);
    assert_eq!(taken, Literal::default());
    let v = vectors("inhabiteddefault.json");
    let lit: Literal = Literal::from_json(v["literal"].as_str().unwrap()).unwrap();
    assert_eq!(literal_next(&lit), literal_next(&Literal::default()));
    let d: Derived = Derived::from_json(v["derived"].as_str().unwrap()).unwrap();
    assert_eq!(derived_next(&d), derived_next(&Derived::default()));
    let m: Mode = Mode::from_json(v["mode"].as_str().unwrap()).unwrap();
    assert_eq!(mode_level(m), mode_level(Mode::default()));
}
