//! Money formatting and parsing (Examples/Money.lean; port of
//! tests/ts/money.test.ts), against tests/vectors/money.json.

use fixtures::examples::money::{charge_remainder, cents_add, convert_cents, format, ledger_balance, parse, percent_of, round_cents, split_charge};
use fixtures::rt::{float_of_bits, List};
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
        let f = format(&int(s(c, "cents")));
        let actual = json!({ "format": f.clone(), "parse": opt(parse(&f)), "parsePlain": opt(parse(s(c, "plain"))) });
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
        assert_eq!(opt(parse(s(c, "input"))), c["parse"], "{:?}", s(c, "input"));
    }
}

// Float and Int64 money ops (Examples/Money.lean; §3.4): round to a cent,
// convert at a Float rate, apply a percentage, truncating splits, and the
// wrapping ledger, against tests/vectors/money.json.
#[test]
fn float_int64_money_ops() {
    let v = vectors("money.json");
    let round = v["round"].as_array().unwrap();
    assert_eq!(round.len(), 17);
    for c in round {
        assert_eq!(round_cents(float_of_bits(s(c, "bits").parse().unwrap())).to_string(), s(c, "round"), "{}", s(c, "x"));
    }
    let conv = v["convert"].as_array().unwrap();
    assert_eq!(conv.len(), 12);
    for c in conv {
        let amount: i64 = s(c, "amount").parse().unwrap();
        let rate = float_of_bits(s(c, "rateBits").parse().unwrap());
        assert_eq!(convert_cents(amount, rate).to_string(), s(c, "convert"), "{}", s(c, "rate"));
    }
    let pct = v["percent"].as_array().unwrap();
    assert_eq!(pct.len(), 10);
    for c in pct {
        let amount: i64 = s(c, "amount").parse().unwrap();
        let p = float_of_bits(s(c, "pctBits").parse().unwrap());
        assert_eq!(percent_of(amount, p).to_string(), s(c, "percent"), "{}", s(c, "pct"));
    }
    let split = v["split"].as_array().unwrap();
    assert_eq!(split.len(), 10);
    for c in split {
        let amount: i64 = s(c, "amount").parse().unwrap();
        let n: i64 = s(c, "n").parse().unwrap();
        assert_eq!(split_charge(amount, n).to_string(), s(c, "split"));
        assert_eq!(charge_remainder(amount, n).to_string(), s(c, "remainder"));
    }
    let add = v["add"].as_array().unwrap();
    assert_eq!(add.len(), 6);
    for c in add {
        let a: i64 = s(c, "a").parse().unwrap();
        let b: i64 = s(c, "b").parse().unwrap();
        assert_eq!(cents_add(a, b).to_string(), s(c, "sum"), "{}", s(c, "a"));
    }
    let ledger = v["ledger"].as_array().unwrap();
    assert_eq!(ledger.len(), 4);
    for c in ledger {
        let charges: List<i64> = c["charges"]
            .as_array().unwrap().iter()
            .map(|ch| ch.as_str().unwrap().parse::<i64>().unwrap()).collect();
        assert_eq!(ledger_balance(charges).to_string(), s(c, "balance"));
    }
}
