//! Luhn and IBAN validation (Examples/Validators.lean; port of
//! tests/ts/validators.test.ts), against tests/vectors/validators.json.

use fixtures::examples::validators::{
    byte_checksum, fits_i16, fits_i32, fits_i8, frame_valid, iban_check_digits, iban_valid,
    luhn_check_digit, luhn_valid, parse_i16, parse_i32, parse_i8, parse_int64, wire_count,
};
use leanto_rs_tests::{int, s, vectors};
use serde_json::{json, Value};

#[test]
fn luhn_reproduces_every_lean_verdict_and_check_digit() {
    let v = vectors("validators.json");
    let cases = v["luhn"].as_array().unwrap();
    assert_eq!(cases.len(), 110);
    for c in cases {
        let input = s(c, "input");
        let actual = json!({ "valid": luhn_valid(input), "checkDigit": luhn_check_digit(input).to_string() });
        let expected = json!({ "valid": c["valid"], "checkDigit": c["checkDigit"] });
        assert_eq!(actual, expected, "{input:?}");
    }
}

#[test]
fn iban_reproduces_every_lean_verdict_and_check_digits() {
    let v = vectors("validators.json");
    let cases = v["iban"].as_array().unwrap();
    assert_eq!(cases.len(), 81);
    for c in cases {
        assert_eq!(json!(iban_valid(s(c, "input"))), c["valid"], "{:?}", s(c, "input"));
    }
    let checks = v["ibanCheckDigits"].as_array().unwrap();
    assert_eq!(checks.len(), 50);
    for c in checks {
        let (country, bban) = (s(c, "country"), s(c, "bban"));
        let d = iban_check_digits(country, bban);
        let actual = json!({ "checkDigits": d.clone(), "valid": iban_valid(&format!("{country}{d}{bban}")) });
        let expected = json!({ "checkDigits": c["checkDigits"], "valid": c["valid"] });
        assert_eq!(actual, expected, "{country} {bban}");
    }
}

// Fixed-width integer fields (Examples/Validators.lean): range checks, signed
// decimal parses that reject what does not fit, and the signed bytes of a
// frame's length and checksum, against tests/vectors/validators.json.
#[test]
fn fixed_width_fields() {
    let v = vectors("validators.json");
    let fits = v["fits"].as_array().unwrap();
    assert_eq!(fits.len(), 19);
    for c in fits {
        let x = int(s(c, "v"));
        assert_eq!(json!({ "fitsI8": fits_i8(&x), "fitsI16": fits_i16(&x), "fitsI32": fits_i32(&x) }),
            json!({ "fitsI8": c["fitsI8"], "fitsI16": c["fitsI16"], "fitsI32": c["fitsI32"] }), "{}", s(c, "v"));
    }
    let parses = v["parses"].as_array().unwrap();
    assert_eq!(parses.len(), 25);
    for c in parses {
        let input = s(c, "input");
        let opt = |o: Option<String>| o.map_or(value_null(), Value::String);
        assert_eq!(json!({ "i8": opt(parse_i8(input).map(|x| x.to_string())),
                           "i16": opt(parse_i16(input).map(|x| x.to_string())),
                           "i32": opt(parse_i32(input).map(|x| x.to_string())),
                           "i64": opt(parse_int64(input).map(|x| x.to_string())) }),
            json!({ "i8": c["i8"], "i16": c["i16"], "i32": c["i32"], "i64": c["i64"] }), "{input:?}");
    }
    let bytes = v["bytes"].as_array().unwrap();
    assert_eq!(bytes.len(), 6);
    for c in bytes {
        assert_eq!(wire_count(s(c, "payload")).to_string(), s(c, "wireCount"));
        assert_eq!(byte_checksum(s(c, "payload")).to_string(), s(c, "checksum"));
    }
    let frames = v["frames"].as_array().unwrap();
    assert_eq!(frames.len(), 6);
    for c in frames {
        let count = int(s(c, "count"));
        let chk = int(s(c, "checksum"));
        assert_eq!(frame_valid(&count, &chk, s(c, "payload")), c["valid"].as_bool().unwrap(), "{}", json!(c));
    }
}

fn value_null() -> Value {
    Value::Null
}
