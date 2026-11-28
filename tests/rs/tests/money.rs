//! Money formatting and parsing (Examples/Money.lean; port of
//! tests/ts/money.test.ts), against tests/vectors/money.json.

use fixtures::examples::money::{format, parse};
use leanto_rs_tests::{int, s, vectors};
use serde_json::{Value, json};

fn opt(x: Option<fixtures::rt::Int>) -> Value {
    x.map_or(Value::Null, |n| Value::String(n.to_string()))
}

#[test]
fn format_and_parse_reproduce_every_lean_amount() {
    let v = vectors("money.json");
    let cases = v["format"].as_array().unwrap();
    assert_eq!(cases.len(), 346);
    for c in cases {
        let f = format(int(s(c, "cents")));
        let actual = json!({ "format": f.clone(), "parse": opt(parse(f)), "parsePlain": opt(parse(s(c, "plain").into())) });
        let expected = json!({ "format": c["format"], "parse": c["parse"], "parsePlain": c["parsePlain"] });
        assert_eq!(actual, expected, "{}", s(c, "cents"));
    }
}

#[test]
fn parse_accepts_and_rejects_as_lean_does() {
    let v = vectors("money.json");
    let cases = v["parse"].as_array().unwrap();
    assert_eq!(cases.len(), 63);
    for c in cases {
        assert_eq!(opt(parse(s(c, "input").into())), c["parse"], "{:?}", s(c, "input"));
    }
}
