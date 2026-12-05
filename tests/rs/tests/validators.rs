//! Luhn and IBAN validation (Examples/Validators.lean; port of
//! tests/ts/validators.test.ts), against tests/vectors/validators.json.

use fixtures::examples::validators::{iban_check_digits, iban_valid, luhn_check_digit, luhn_valid};
use leanto_rs_tests::{s, vectors};
use serde_json::json;

#[test]
fn luhn_reproduces_every_lean_verdict_and_check_digit() {
    let v = vectors("validators.json");
    let cases = v["luhn"].as_array().unwrap();
    assert_eq!(cases.len(), 110);
    for c in cases {
        let input = s(c, "input");
        let actual = json!({ "valid": luhn_valid(input.into()), "checkDigit": luhn_check_digit(input.into()).to_string() });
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
        assert_eq!(json!(iban_valid(s(c, "input").into())), c["valid"], "{:?}", s(c, "input"));
    }
    let checks = v["ibanCheckDigits"].as_array().unwrap();
    assert_eq!(checks.len(), 50);
    for c in checks {
        let (country, bban) = (s(c, "country"), s(c, "bban"));
        let d = iban_check_digits(country.into(), bban.into());
        let actual = json!({ "checkDigits": d.clone(), "valid": iban_valid(format!("{country}{d}{bban}")) });
        let expected = json!({ "checkDigits": c["checkDigits"], "valid": c["valid"] });
        assert_eq!(actual, expected, "{country} {bban}");
    }
}
