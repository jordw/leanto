//! The semantics every runtime must preserve (docs/design.md §3.4;
//! Fixtures/Semantics.lean), replayed from tests/vectors/semantics.json, whose
//! expected values Lean computed (tests/vectors/Semantics.lean): Nat
//! truncating subtraction, division and modulo by zero, Euclidean Int
//! division, UIntN wrapping and shifts modulo the width, unsigned UInt64 above
//! 2^63, String.length in code points, an enum match into a join point,
//! simultaneous assignment, and closures built in loops.

use fixtures::fixtures::semantics::{self as sem, Color};
use fixtures::rt::{Int, List, Nat};
use leanto_rs_tests::{int, nat, s, vectors};
use serde_json::Value;

/// A result as the vectors encode it: numbers as decimal strings, a
/// right-nested tuple as a flat array.
trait ToJson {
    fn json(&self) -> Value;
    /// Appends the elements of a flattened tuple (a non-tuple is one).
    fn flat(&self, out: &mut Vec<Value>) {
        out.push(self.json());
    }
}

macro_rules! decimal_json {
    ($($t:ty),*) => {$(
        impl ToJson for $t {
            fn json(&self) -> Value {
                Value::String(self.to_string())
            }
        }
    )*};
}

decimal_json!(Nat, Int, u8, u16, u32, u64);

impl ToJson for bool {
    fn json(&self) -> Value {
        Value::Bool(*self)
    }
}

impl ToJson for String {
    fn json(&self) -> Value {
        Value::String(self.clone())
    }
}

/// A `Char` is a `char`; the vectors encode it as a one-character string.
impl ToJson for char {
    fn json(&self) -> Value {
        Value::String(self.to_string())
    }
}

fn ch(a: &[Value], i: usize) -> char {
    arg(a, i).chars().next().expect("a character")
}

impl<T: ToJson> ToJson for Option<T> {
    fn json(&self) -> Value {
        self.as_ref().map_or(Value::Null, ToJson::json)
    }
}

/// `[[k, v], …]` as a list of `(Int, Nat)` pairs.
fn pairs(a: &[Value], i: usize) -> List<(Int, Nat)> {
    a[i].as_array()
        .unwrap_or_else(|| panic!("argument {i} is not a list"))
        .iter()
        .map(|p| {
            let kv = p.as_array().expect("a pair");
            (int(kv[0].as_str().expect("a key")), nat(kv[1].as_str().expect("a value")))
        })
        .collect()
}

/// `[[s, n], …]` as a list of `(String, Nat)` pairs.
fn strs_nats(a: &[Value], i: usize) -> List<(String, Nat)> {
    a[i].as_array()
        .unwrap_or_else(|| panic!("argument {i} is not a list"))
        .iter()
        .map(|p| {
            let kv = p.as_array().expect("a pair");
            (kv[0].as_str().expect("a string").to_string(), nat(kv[1].as_str().expect("a value")))
        })
        .collect()
}

impl<T: ToJson> ToJson for List<T> {
    fn json(&self) -> Value {
        Value::Array(self.iter().map(ToJson::json).collect())
    }
}

impl<A: ToJson, B: ToJson> ToJson for (A, B) {
    fn json(&self) -> Value {
        let mut out = Vec::new();
        self.flat(&mut out);
        Value::Array(out)
    }

    fn flat(&self, out: &mut Vec<Value>) {
        out.push(self.0.json());
        self.1.flat(out);
    }
}

fn arg(a: &[Value], i: usize) -> &str {
    a[i].as_str()
        .unwrap_or_else(|| panic!("argument {i} is not a string"))
}

fn uint<T: std::str::FromStr>(a: &[Value], i: usize) -> T {
    arg(a, i)
        .parse()
        .unwrap_or_else(|_| panic!("argument {i} out of range"))
}

fn list<T>(a: &[Value], i: usize, f: impl Fn(&str) -> T) -> List<T> {
    a[i].as_array()
        .unwrap_or_else(|| panic!("argument {i} is not a list"))
        .iter()
        .map(|x| f(x.as_str().expect("a decimal string")))
        .collect()
}

fn color(name: &str) -> Color {
    match name {
        "red" => Color::Red,
        "green" => Color::Green,
        "blue" => Color::Blue,
        _ => panic!("unknown Color {name}"),
    }
}

/// The generated function a case names, applied to its arguments; `None` for
/// an unknown `fn`.
fn run(f: &str, a: &[Value]) -> Option<Value> {
    let n = |i| nat(arg(a, i));
    let z = |i| int(arg(a, i));
    let nats = |i| list(a, i, nat);
    let r = match f {
        "natArith" => sem::nat_arith(n(0), n(1)).json(),
        "natCmp" => sem::nat_cmp(n(0), n(1)).json(),
        "natShifts" => sem::nat_shifts(n(0), n(1)).json(),
        "natBits" => sem::nat_bits(n(0), n(1)).json(),
        "natPow" => sem::nat_pow(n(0), n(1)).json(),
        "intArith" => sem::int_arith(z(0), z(1)).json(),
        "intCmp" => sem::int_cmp(z(0), z(1)).json(),
        "intUnary" => sem::int_unary(z(0)).json(),
        "u8Arith" => sem::u8_arith(uint(a, 0), uint(a, 1)).json(),
        "u8Bits" => sem::u8_bits(uint(a, 0), uint(a, 1)).json(),
        "u8Cmp" => sem::u8_cmp(uint(a, 0), uint(a, 1)).json(),
        "u8Unary" => sem::u8_unary(uint(a, 0)).json(),
        "u8OfNat" => sem::u8_of_nat(n(0)).json(),
        "u16Arith" => sem::u16_arith(uint(a, 0), uint(a, 1)).json(),
        "u16Bits" => sem::u16_bits(uint(a, 0), uint(a, 1)).json(),
        "u16Cmp" => sem::u16_cmp(uint(a, 0), uint(a, 1)).json(),
        "u16Unary" => sem::u16_unary(uint(a, 0)).json(),
        "u16OfNat" => sem::u16_of_nat(n(0)).json(),
        "u32Arith" => sem::u32_arith(uint(a, 0), uint(a, 1)).json(),
        "u32Bits" => sem::u32_bits(uint(a, 0), uint(a, 1)).json(),
        "u32Cmp" => sem::u32_cmp(uint(a, 0), uint(a, 1)).json(),
        "u32Unary" => sem::u32_unary(uint(a, 0)).json(),
        "u32OfNat" => sem::u32_of_nat(n(0)).json(),
        "u64Arith" => sem::u64_arith(uint(a, 0), uint(a, 1)).json(),
        "u64Bits" => sem::u64_bits(uint(a, 0), uint(a, 1)).json(),
        "u64Cmp" => sem::u64_cmp(uint(a, 0), uint(a, 1)).json(),
        "u64Unary" => sem::u64_unary(uint(a, 0)).json(),
        "u64OfNat" => sem::u64_of_nat(n(0)).json(),
        "u64PairsEq" => {
            let u64s = |i| list(a, i, |x| x.parse::<u64>().expect("a UInt64"));
            sem::u64_pairs_eq(u64s(0), u64s(1)).json()
        }
        "strLen" => sem::str_len(arg(a, 0).to_string()).json(),
        "pick" => sem::pick(color(arg(a, 0)), n(1)).json(),
        "swapLoop" => sem::swap_loop(n(0), n(1), n(2)).json(),
        "captureLoop" => sem::capture_loop(nats(0)).json(),
        "closures" => sem::closures(nats(0)).json(),
        "selfRefs" => sem::self_refs(nats(0)).json(),
        "adders" => sem::adders(nats(0), n(1)).json(),
        "pickers" => sem::pickers(nats(0), n(1)).json(),
        "strChars" => sem::str_chars(arg(a, 0).to_string()).json(),
        "strOfChars" => {
            sem::str_of_chars(list(a, 0, |x| x.chars().next().expect("a character"))).json()
        }
        "strUpper" => sem::str_upper(arg(a, 0).to_string()).json(),
        "strPush" => sem::str_push(arg(a, 0).to_string(), ch(a, 1)).json(),
        "strSplitOn" => sem::str_split_on(arg(a, 0).to_string(), arg(a, 1).to_string()).json(),
        "charsOps" => sem::chars_ops(arg(a, 0).to_string(), ch(a, 1)).json(),
        "charCode" => sem::char_code(ch(a, 0)).json(),
        "charOfNat" => sem::char_of_nat(n(0)).json(),
        "charCmp" => sem::char_cmp(ch(a, 0), ch(a, 1)).json(),
        "charVsLits" => sem::char_vs_lits(ch(a, 0)).json(),
        "charClass" => sem::char_class(ch(a, 0)).json(),
        "charCase" => sem::char_case(ch(a, 0)).json(),
        "bangs" => sem::bangs(nats(0), n(1)).json(),
        "arrBang" => sem::arr_bang(list(a, 0, |x| x.to_string()), n(1)).json(),
        "optBang" => sem::opt_bang(if a[0].is_null() { None } else { Some(z(0)) }).json(),
        "panicStr" => sem::panic_str(n(0)).json(),
        "panicTail" => sem::panic_tail(nats(0)).json(),
        "panicChar" => sem::panic_char(arg(a, 0).to_string()).json(),
        "setOps" => sem::set_ops(list(a, 0, int), list(a, 1, int)).json(),
        "distinctChars" => sem::distinct_chars(arg(a, 0).to_string()).json(),
        "foldrOps" => sem::foldr_ops(nats(0)).json(),
        "idxOps" => sem::idx_ops(list(a, 0, int)).json(),
        "setAlgebra" => sem::set_algebra(list(a, 0, int), list(a, 1, int)).json(),
        "mapAlgebra" => sem::map_algebra(pairs(a, 0), pairs(a, 1)).json(),
        "orderFree" => sem::order_free(list(a, 0, int), strs_nats(a, 1)).json(),
        "valueKeys" => sem::value_keys(pairs(a, 0), strs_nats(a, 1)).json(),
        _ => return None,
    };
    Some(r)
}

#[test]
fn every_case_matches_lean() {
    let v = vectors("semantics.json");
    let cases = v.as_array().expect("an array of cases");
    assert!(cases.len() > 7000, "only {} cases", cases.len());
    let mut failures = Vec::new();
    for c in cases {
        let f = s(c, "fn");
        let a = c["args"].as_array().expect("args");
        match run(f, a) {
            None => failures.push(format!("unknown fn {f}")),
            Some(got) if got != c["result"] => failures.push(format!(
                "{f} {}: got {got}, want {}",
                c["args"], c["result"]
            )),
            Some(_) => {}
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
