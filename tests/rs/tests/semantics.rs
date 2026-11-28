//! The semantics of plan.md §3.4, against values computed by Lean
//! (tests/vectors/semantics.json, from tests/vectors/Semantics.lean): the
//! runtime's `Nat`/`Int` operators (across the 64-bit fast-path boundary),
//! and `UIntN` operations written exactly as the Rust backend prints them.

use examples::rt::{self, Int, Nat};
use leanto_rs_tests::{int, nat, s, vectors};
use serde_json::Value;

fn args(c: &Value) -> Vec<&str> {
    c["args"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a.as_str().unwrap())
        .collect()
}

fn b(x: bool) -> Nat {
    Nat::from(u64::from(x))
}

#[test]
fn nat_operators_match_lean() {
    let v = vectors("semantics.json");
    let cases = v["nat"].as_array().unwrap();
    assert!(cases.len() > 1000);
    for c in cases {
        let a = args(c);
        let (x, y) = (nat(a[0]), nat(a[1]));
        let r = match s(c, "op") {
            "nat_add" => &x + &y,
            "nat_sub" => &x - &y,
            "nat_mul" => &x * &y,
            "nat_div" => &x / &y,
            "nat_mod" => &x % &y,
            "nat_lt" => b(x < y),
            "nat_shr" => &x >> &y,
            "nat_shl" => &x << &y,
            op => panic!("unknown op {op}"),
        };
        assert_eq!(r, nat(s(c, "result")), "{} {:?}", s(c, "op"), a);
        // the owned and literal forms agree with the borrowed one
        if let Some(k) = y.to_u64() {
            let r2 = match s(c, "op") {
                "nat_add" => x.clone() + k,
                "nat_sub" => x.clone() - k,
                "nat_mul" => x.clone() * k,
                "nat_div" => x.clone() / k,
                "nat_mod" => x.clone() % k,
                "nat_lt" => b(x < k),
                "nat_shr" => x.clone() >> k,
                _ => x.clone() << k,
            };
            assert_eq!(r2, r, "{} {:?} (u64 operand)", s(c, "op"), a);
        }
    }
}

#[test]
fn int_operators_match_lean() {
    let v = vectors("semantics.json");
    let cases = v["int"].as_array().unwrap();
    assert!(cases.len() > 1000);
    for c in cases {
        let a = args(c);
        let x = int(a[0]);
        let op = s(c, "op");
        let r: String = match op {
            "int_neg" => (-&x).to_string(),
            "int_to_nat" => x.to_nat().to_string(),
            "int_nat_abs" => x.nat_abs().to_string(),
            _ => {
                let y = int(a[1]);
                match op {
                    "int_add" => (&x + &y).to_string(),
                    "int_sub" => (&x - &y).to_string(),
                    "int_mul" => (x.clone() * y).to_string(),
                    "int_div" => (&x / &y).to_string(),
                    "int_mod" => (x % y).to_string(),
                    "int_lt" => u8::from(int(a[0]) < int(a[1])).to_string(),
                    _ => panic!("unknown op {op}"),
                }
            }
        };
        assert_eq!(r, s(c, "result"), "{op} {a:?}");
    }
}

/// `UInt<bits>` operations as `Backend/Rust.lean` prints them.
macro_rules! uint_case {
    ($t:ty, $bits:expr, $op:expr, $a:expr, $b:expr) => {{
        let a: $t = $a.parse().unwrap();
        let b: $t = $b.parse().unwrap_or(0);
        let r: u128 = match $op {
            "add" => a.wrapping_add(b) as u128,
            "sub" => a.wrapping_sub(b) as u128,
            "mul" => a.wrapping_mul(b) as u128,
            "div" => a.checked_div(b).unwrap_or(0) as u128,
            "mod" => a.checked_rem(b).unwrap_or(a) as u128,
            "and" => (a & b) as u128,
            "or" => (a | b) as u128,
            "xor" => (a ^ b) as u128,
            "shl" => a.wrapping_shl(b as u32) as u128,
            "shr" => a.wrapping_shr(b as u32) as u128,
            "not" => (!a) as u128,
            op => panic!("unknown op {op}"),
        };
        r
    }};
}

#[test]
fn uint_n_operations_match_lean() {
    let v = vectors("semantics.json");
    let cases = v["uint"].as_array().unwrap();
    assert!(cases.len() > 1000);
    for c in cases {
        let a = args(c);
        let op = s(c, "op");
        let (bits, name) = op.trim_start_matches("uint").split_once('_').unwrap();
        let r: u128 = if name == "of_nat" {
            let n = nat(a[0]);
            match bits {
                "8" => n.to_u8_wrapping() as u128,
                "16" => n.to_u16_wrapping() as u128,
                "32" => n.to_u32_wrapping() as u128,
                _ => n.to_u64_wrapping() as u128,
            }
        } else {
            let y = a.get(1).copied().unwrap_or("0");
            match bits {
                "8" => uint_case!(u8, 8, name, a[0], y),
                "16" => uint_case!(u16, 16, name, a[0], y),
                "32" => uint_case!(u32, 32, name, a[0], y),
                _ => uint_case!(u64, 64, name, a[0], y),
            }
        };
        assert_eq!(r.to_string(), s(c, "result"), "{op} {a:?}");
    }
}

#[test]
fn string_length_counts_code_points() {
    let v = vectors("semantics.json");
    for c in v["stringLength"].as_array().unwrap() {
        assert_eq!(
            rt::str_length(s(c, "s")),
            nat(s(c, "length")),
            "{:?}",
            s(c, "s")
        );
    }
}

#[test]
fn big_values_round_trip_and_compare() {
    let big = nat("340282366920938463463374607431768211463"); // 2^128 + 7
    assert_eq!(big.to_string(), "340282366920938463463374607431768211463");
    assert!(big > u64::MAX);
    assert_eq!(&big - &big, Nat::from(0));
    assert_eq!(Int::from(big.clone()).to_nat(), big);
    assert_eq!((Nat::from(u64::MAX) + 1u64).to_u64(), None);
    assert_eq!((Nat::from(u64::MAX) + 1u64 - 1u64).to_u64(), Some(u64::MAX));
}
