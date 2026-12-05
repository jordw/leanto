//! Every generated type derives `PartialEq, Eq, PartialOrd, Ord, Hash`,
//! structurally, even when the Lean type has its own `BEq` or `Ord`
//! instance. Lean code (and the generated functions) use the instance; a
//! host using `==`, `sort`, `HashSet`, `BTreeMap` gets the derived one.
//! Probe/Eq.lean: `Key` has a case-insensitive `BEq`; `Rev` a reversed `Ord`.
use eq::probe::eq::{Key, Rev, key_eq, rev_lt};
use eq::rt::Nat;

fn main() {
    let (a, b) = (Key { name: "Ab".into() }, Key { name: "aB".into() });
    println!("Lean `a == b` (generated key_eq): {}", key_eq(a.clone(), b.clone()));
    println!("Rust `a == b` (derived PartialEq): {}", a == b);
    let (x, y) = (Rev { v: Nat::from(1) }, Rev { v: Nat::from(2) });
    println!("Lean `x < y` (generated rev_lt):  {}", rev_lt(x.clone(), y.clone()));
    println!("Rust `x < y` (derived Ord):       {}", x < y);
}
