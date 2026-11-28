//! Semantic versioning (Examples/Semver.lean; port of tests/ts/semver.test.ts):
//! parsing, precedence and ranges are generated from Lean. Every case must
//! match Lean's own result (tests/vectors/semver.json, from
//! tests/vectors/Semver.lean).

use fixtures::examples::semver::{Ident, Version, range_parse, satisfies, version_compare, version_parse, version_to_string};
use fixtures::init::data::ord::basic::Ordering;
use leanto_rs_tests::{s, vectors};
use serde_json::{Value, json};

fn version_json(v: &Version) -> Value {
    let pre: Vec<Value> = v
        .pre
        .iter()
        .map(|i| match i {
            Ident::Num { n } => json!({ "num": n.to_string() }),
            Ident::Alnum { s } => json!({ "alnum": s }),
        })
        .collect();
    json!({
        "major": v.major.to_string(), "minor": v.minor.to_string(), "patch": v.patch.to_string(),
        "pre": pre, "build": v.build.iter().collect::<Vec<_>>(), "printed": version_to_string(v.clone()),
    })
}

fn parsed(s: &str) -> Version {
    version_parse(s.to_string()).unwrap_or_else(|| panic!("{s} parses"))
}

fn ordering(o: Ordering) -> &'static str {
    match o {
        Ordering::Lt => "lt",
        Ordering::Eq => "eq",
        Ordering::Gt => "gt",
    }
}

#[test]
fn parse_and_print() {
    let v = vectors("semver.json");
    let cases = v["parse"].as_array().unwrap();
    assert_eq!(cases.len(), 69);
    for c in cases {
        let got = version_parse(s(c, "input").to_string()).map_or(Value::Null, |v| version_json(&v));
        assert_eq!(got, c["result"], "{:?}", s(c, "input"));
    }
}

#[test]
fn precedence() {
    let v = vectors("semver.json");
    let cases = v["compare"].as_array().unwrap();
    assert_eq!(cases.len(), 1024);
    for c in cases {
        let got = ordering(version_compare(parsed(s(c, "a")), parsed(s(c, "b"))));
        assert_eq!(got, s(c, "result"), "{} vs {}", s(c, "a"), s(c, "b"));
    }
}

#[test]
fn ranges() {
    let v = vectors("semver.json");
    for c in v["ranges"].as_array().unwrap() {
        let got = range_parse(s(c, "range").to_string()).is_some();
        assert_eq!(Value::Bool(got), c["valid"], "{:?}", s(c, "range"));
    }
    let cases = v["satisfies"].as_array().unwrap();
    assert_eq!(cases.len(), 999);
    for c in cases {
        let got = satisfies(s(c, "range").to_string(), parsed(s(c, "version")));
        assert_eq!(Value::Bool(got), c["result"], "{} in {:?}", s(c, "version"), s(c, "range"));
    }
}
