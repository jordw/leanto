use callbacks_repr::rt::{Int, Nat};
use callbacks_repr::tests::fixtures::small::fixtures::callbacks_repr::{via_nat, via_int, via_u8, via_u16, via_u32, via_u64, via_char, via_str, via_bool};

// the same lines as Answers.lean: a character is its code point, a string its length and code points
fn cps_str(s: &str) -> String {
    let cps: Vec<String> = s.chars().map(|c| (c as u32).to_string()).collect();
    format!("{}:{}", cps.len(), cps.join(","))
}

fn show_nat(x: Nat) -> String { x.to_string() }
fn show_int(x: Int) -> String { x.to_string() }
fn show_u8(x: u8) -> String { x.to_string() }
fn show_u16(x: u16) -> String { x.to_string() }
fn show_u32(x: u32) -> String { x.to_string() }
fn show_u64(x: u64) -> String { x.to_string() }
fn show_char(x: char) -> String { (x as u32).to_string() }
fn show_str(x: String) -> String { cps_str(&x) }
fn show_bool(x: bool) -> String { x.to_string() }

fn main() {
    println!("{}", format!("viaNat id {} -> {}", show_nat(Nat::from(0u64)), show_nat(via_nat(&(|x| x), Nat::from(0u64)))));
    println!("{}", format!("viaNat id {} -> {}", show_nat(Nat::from(18446744073709551615u64)), show_nat(via_nat(&(|x| x), Nat::from(18446744073709551615u64)))));
    println!("{}", format!("viaNat id {} -> {}", show_nat(Nat::from(9007199254740993u64)), show_nat(via_nat(&(|x| x), Nat::from(9007199254740993u64)))));
    println!("{}", format!("viaNat k {} -> {}", show_nat(Nat::from(1u64)), show_nat(via_nat(&(|_x| Nat::from(18446744073709551615u64)), Nat::from(1u64)))));
    println!("{}", format!("viaInt id {} -> {}", show_int(Int::from(0i64)), show_int(via_int(&(|x| x), Int::from(0i64)))));
    println!("{}", format!("viaInt id {} -> {}", show_int(Int::from(-1i64)), show_int(via_int(&(|x| x), Int::from(-1i64)))));
    println!("{}", format!("viaInt id {} -> {}", show_int(Int::from(i64::MIN)), show_int(via_int(&(|x| x), Int::from(i64::MIN)))));
    println!("{}", format!("viaInt id {} -> {}", show_int(Int::from(9223372036854775807i64)), show_int(via_int(&(|x| x), Int::from(9223372036854775807i64)))));
    println!("{}", format!("viaInt k {} -> {}", show_int(Int::from(0i64)), show_int(via_int(&(|_x| Int::from(-5i64)), Int::from(0i64)))));
    println!("{}", format!("viaInt k {} -> {}", show_int(Int::from(-3i64)), show_int(via_int(&(|_x| Int::from(i64::MIN)), Int::from(-3i64)))));
    println!("{}", format!("viaU8 id {} -> {}", show_u8(0u8), show_u8(via_u8(&(|x| x), 0u8))));
    println!("{}", format!("viaU8 id {} -> {}", show_u8(255u8), show_u8(via_u8(&(|x| x), 255u8))));
    println!("{}", format!("viaU8 k {} -> {}", show_u8(1u8), show_u8(via_u8(&(|_x| 255u8), 1u8))));
    println!("{}", format!("viaU16 id {} -> {}", show_u16(0u16), show_u16(via_u16(&(|x| x), 0u16))));
    println!("{}", format!("viaU16 id {} -> {}", show_u16(65535u16), show_u16(via_u16(&(|x| x), 65535u16))));
    println!("{}", format!("viaU16 k {} -> {}", show_u16(1u16), show_u16(via_u16(&(|_x| 65535u16), 1u16))));
    println!("{}", format!("viaU32 id {} -> {}", show_u32(0u32), show_u32(via_u32(&(|x| x), 0u32))));
    println!("{}", format!("viaU32 id {} -> {}", show_u32(4294967295u32), show_u32(via_u32(&(|x| x), 4294967295u32))));
    println!("{}", format!("viaU32 k {} -> {}", show_u32(1u32), show_u32(via_u32(&(|_x| 4294967295u32), 1u32))));
    println!("{}", format!("viaU64 id {} -> {}", show_u64(0u64), show_u64(via_u64(&(|x| x), 0u64))));
    println!("{}", format!("viaU64 id {} -> {}", show_u64(9223372036854775808u64), show_u64(via_u64(&(|x| x), 9223372036854775808u64))));
    println!("{}", format!("viaU64 id {} -> {}", show_u64(18446744073709551615u64), show_u64(via_u64(&(|x| x), 18446744073709551615u64))));
    println!("{}", format!("viaU64 k {} -> {}", show_u64(0u64), show_u64(via_u64(&(|_x| 18446744073709551615u64), 0u64))));
    println!("{}", format!("viaU64 k {} -> {}", show_u64(18446744073709551615u64), show_u64(via_u64(&(|_x| 0u64), 18446744073709551615u64))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(97).unwrap()), show_char(via_char(&(|x| x), char::from_u32(97).unwrap()))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(55295).unwrap()), show_char(via_char(&(|x| x), char::from_u32(55295).unwrap()))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(57344).unwrap()), show_char(via_char(&(|x| x), char::from_u32(57344).unwrap()))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(65535).unwrap()), show_char(via_char(&(|x| x), char::from_u32(65535).unwrap()))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(65536).unwrap()), show_char(via_char(&(|x| x), char::from_u32(65536).unwrap()))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(128512).unwrap()), show_char(via_char(&(|x| x), char::from_u32(128512).unwrap()))));
    println!("{}", format!("viaChar id {} -> {}", show_char(char::from_u32(1114111).unwrap()), show_char(via_char(&(|x| x), char::from_u32(1114111).unwrap()))));
    println!("{}", format!("viaChar k {} -> {}", show_char(char::from_u32(97).unwrap()), show_char(via_char(&(|_x| char::from_u32(128512).unwrap()), char::from_u32(97).unwrap()))));
    println!("{}", format!("viaChar k {} -> {}", show_char(char::from_u32(128512).unwrap()), show_char(via_char(&(|_x| char::from_u32(97).unwrap()), char::from_u32(128512).unwrap()))));
    println!("{}", format!("viaChar k {} -> {}", show_char(char::from_u32(128512).unwrap()), show_char(via_char(&(|_x| char::from_u32(1114111).unwrap()), char::from_u32(128512).unwrap()))));
    println!("{}", format!("viaStr id {} -> {}", show_str("".to_string()), show_str(via_str(&(|x| x), "".to_string()))));
    println!("{}", format!("viaStr id {} -> {}", show_str("\u{e9}".to_string()), show_str(via_str(&(|x| x), "\u{e9}".to_string()))));
    println!("{}", format!("viaStr id {} -> {}", show_str("\u{1f600}\u{78}".to_string()), show_str(via_str(&(|x| x), "\u{1f600}\u{78}".to_string()))));
    println!("{}", format!("viaStr id {} -> {}", show_str("\u{61}\u{0}\u{62}".to_string()), show_str(via_str(&(|x| x), "\u{61}\u{0}\u{62}".to_string()))));
    println!("{}", format!("viaStr id {} -> {}", show_str("\u{ff}\u{1f600}\u{ffff}".to_string()), show_str(via_str(&(|x| x), "\u{ff}\u{1f600}\u{ffff}".to_string()))));
    println!("{}", format!("viaStr k {} -> {}", show_str("\u{61}\u{62}\u{63}".to_string()), show_str(via_str(&(|_x| "".to_string()), "\u{61}\u{62}\u{63}".to_string()))));
    println!("{}", format!("viaStr k {} -> {}", show_str("".to_string()), show_str(via_str(&(|_x| "\u{1f600}".to_string()), "".to_string()))));
    println!("{}", format!("viaStr k {} -> {}", show_str("\u{1f600}".to_string()), show_str(via_str(&(|_x| "\u{61}\u{62}\u{63}".to_string()), "\u{1f600}".to_string()))));
    println!("{}", format!("viaBool id {} -> {}", show_bool(true), show_bool(via_bool(&(|x| x), true))));
    println!("{}", format!("viaBool id {} -> {}", show_bool(false), show_bool(via_bool(&(|x| x), false))));
    println!("{}", format!("viaBool k {} -> {}", show_bool(true), show_bool(via_bool(&(|_x| false), true))));
    println!("{}", format!("viaBool k {} -> {}", show_bool(false), show_bool(via_bool(&(|_x| true), false))));
}
