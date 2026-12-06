//! Decoders of refined types (Fixtures.Refined, audit finding H5; port of
//! tests/ts/refined.test.ts): every case of tests/vectors/refined.json (Lean's
//! verdicts, tests/vectors/Refined.lean) is decoded; a value Lean has must
//! decode, encode back to the same text and give Lean's result; JSON no Lean
//! value encodes to must fail with the `DecodeError` message Lean gives.

use fixtures::fixtures::refined::{
    at_cursor, boxes_codec, cursor_at, cursor_codec, evens_codec, grid_codec, pos_codec, pos_fact, range_codec,
    range_width, shape_area, shape_codec, table_codec,
};
use fixtures::rt::Codec;
use leanto_rs_tests::{nats, s, vectors};
use serde_json::Value;

/// Decode `json`: the value encoded back and the function's result, or the error message.
type Check = Box<dyn Fn(&str) -> Result<(String, Value), String>>;

fn t<T: 'static>(codec: Codec<T>, f: impl Fn(T) -> Value + 'static) -> Check {
    Box::new(move |json: &str| {
        let v = codec.decode(json).map_err(|e| e.to_string())?;
        Ok((codec.encode(&v), f(v)))
    })
}

#[test]
fn decoders_accept_and_reject_refined_values_as_lean_does() {
    let check = |ty: &str| -> Check {
        match ty {
            "Table" => t(table_codec(), |v| Value::from(at_cursor(&v).to_string())),
            "Grid" => t(grid_codec(), |_| Value::Null),
            "Pos" => t(pos_codec(), |v| Value::from(pos_fact(&v))),
            "Range" => t(range_codec(), |v| Value::from(range_width(&v).to_string())),
            "Cursor" => t(cursor_codec(), |v| Value::from(cursor_at(&nats(&[10, 20, 30, 40]), &v).to_string())),
            "Evens" => t(evens_codec(), |_| Value::Null),
            "Shape" => t(shape_codec(), |v| Value::from(shape_area(v).to_string())),
            "Boxes" => t(boxes_codec(), |_| Value::Null),
            _ => panic!("unknown type {ty}"),
        }
    };
    let cases = vectors("refined.json");
    let cases = cases.as_array().expect("an array");
    assert!(!cases.is_empty());
    for c in cases {
        let (ty, json) = (s(c, "type"), s(c, "json"));
        let got = check(ty)(json);
        match c.get("error") {
            Some(e) => assert_eq!(got, Err(e.as_str().expect("a string").to_string()), "{ty} {json}"),
            None => assert_eq!(got, Ok((json.to_string(), c["result"].clone())), "{ty} {json}"),
        }
    }
}
