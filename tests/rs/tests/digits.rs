//! Long decimal digit strings (audit R10): `Nat`/`Int` decoded from JSON
//! (runtime/rs/rt.rs `parse_decimal`, by halves above 1,000 digits) against
//! Lean's remainders of the same numbers (tests/vectors/digits.json, from
//! tests/vectors/Digits.lean), and encoded back to the same digits.

use fixtures::rt::{Int, Nat, int_codec, nat_codec};
use leanto_rs_tests::{int, nat, s, vectors};

#[test]
fn long_digit_strings() {
    let v = vectors("digits.json");
    let cases = v.as_array().expect("an array");
    assert!(cases.len() >= 10);
    let json = |d: &str| format!("\"{d}\"");
    for c in cases {
        let d = s(c, "digits");
        let label = format!("{}… ({} digits)", &d[..d.len().min(12)], d.len());
        let x: Int = int_codec().decode(&json(d)).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert_eq!(x.to_string(), d, "{label}: Int");
        assert_eq!((x.clone() % int("1000000007")).to_string(), s(c, "modP"), "{label}: Int mod p");
        assert_eq!((x % int("18446744073709551616")).to_string(), s(c, "mod64"), "{label}: Int mod 2^64");
        let parsed: Int = d.parse().unwrap();
        assert_eq!(parsed.to_string(), d, "{label}: Int::from_str");
        if !d.starts_with('-') {
            let n: Nat = nat_codec().decode(&json(d)).unwrap_or_else(|e| panic!("{label}: {e}"));
            assert_eq!(n.to_string(), d, "{label}: Nat");
            assert_eq!((n.clone() % nat("1000000007")).to_string(), s(c, "modP"), "{label}: Nat mod p");
            assert_eq!((n % nat("18446744073709551616")).to_string(), s(c, "mod64"), "{label}: Nat mod 2^64");
        }
    }
}
