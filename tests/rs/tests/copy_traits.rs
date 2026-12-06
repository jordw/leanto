//! Fixtures/CopyTraits.lean (audit/rs R14): the copy of a generic type at an
//! `Option` (`SlotAtOptionT`) has the traits of the type it copies, so no
//! structural `PartialEq` disagrees with the hand-written Lean `==`; the
//! generated function is Lean's `==` (tests/vectors/copytraits.json).

use fixtures::fixtures::copy_traits::{SlotAtOptionT, slot_eq, slots};
use fixtures::rt::Nat;
use leanto_rs_tests::vectors;

/// Compiles only when `T` has no `PartialEq` (two impls apply when it has).
macro_rules! assert_no_eq {
    ($t:ty) => {{
        trait NoEq<A> {
            fn check() {}
        }
        impl<T: ?Sized> NoEq<()> for T {}
        impl<T: ?Sized + PartialEq> NoEq<u8> for T {}
        <$t as NoEq<_>>::check();
    }};
}

#[test]
fn copy_has_no_structural_eq() {
    assert_no_eq!(SlotAtOptionT<Nat>);
    let v = vectors("copytraits.json");
    let xs: Vec<SlotAtOptionT<Nat>> = slots().iter().cloned().collect();
    for (i, a) in xs.iter().enumerate() {
        for (j, b) in xs.iter().enumerate() {
            assert_eq!(slot_eq(a.clone(), b.clone()), v["eq"][i][j].as_bool().unwrap(), "{a:?} == {b:?}");
        }
    }
}
