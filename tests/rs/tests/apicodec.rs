//! The API JSON codecs (docs/proposals/api-json.md, `--json api`) against Lean's
//! own vectors: every case of tests/vectors/apicodecs.json (from
//! tests/vectors/ApiCodecs.lean, written by Leanto.EncodeApiJson and
//! DecodeApiJson) is replayed through the generated tests/rs/apigen crate.
//!
//! encode: the value the kind and args name encodes to the JSON text exactly,
//!   and that text decodes back to the value;
//! decode: the JSON text is accepted, and the decoded value encodes to Lean's text;
//! reject: the JSON text is refused with a DecodeError whose text is Lean's.

use fixtures_api_json::rt::{Codec, DecodeError, Map, Nat, TreeMap, api_decode};
use fixtures_api_json::{
    Bytes, Counts, Dict, Event, Level, Mixed, Stock, bytes_api_codec, counts_api_codec, dict_api_codec,
    event_api_codec, labels_api_codec, mixed_api_codec, stock_api_codec,
};
use leanto_rs_tests::vectors;
use serde_json::Value;

/// Encodes `v` to `text`, and decodes `text` back to `v`.
fn round_trip<T: PartialEq + std::fmt::Debug + 'static>(c: &Codec<T>, v: &T, text: &str, label: &str) {
    assert_eq!(c.encode(v), text, "{label}: encode differs from Lean");
    let back = api_decode(c, text).unwrap_or_else(|e| panic!("{label}: decode(Lean's JSON) failed: {e}"));
    assert_eq!(&back, v, "{label}: decode(Lean's JSON) differs");
    assert_eq!(c.encode(&back), text, "{label}: encode(decode(Lean's JSON)) differs");
}

/// The API decoder of `c`, re-encoded.
fn reencode<T: 'static>(c: &Codec<T>, text: &str) -> Result<String, DecodeError> {
    let v = api_decode(c, text)?;
    Ok(c.encode(&v))
}

/// The API decoder of the Lean type `typ`, re-encoded.
fn decode_as(typ: &str, text: &str) -> Result<String, DecodeError> {
    match typ {
        "bytes" => reencode(&bytes_api_codec(), text),
        "counts" => reencode(&counts_api_codec(), text),
        "dict" => reencode(&dict_api_codec(), text),
        "labels" => reencode(&labels_api_codec(), text),
        "event" => reencode(&event_api_codec(), text),
        "stock" => reencode(&stock_api_codec(), text),
        "mixed" => reencode(&mixed_api_codec(), text),
        other => panic!("no Rust codec for {other}"),
    }
}

// The values of tests/vectors/ApiCodecs.lean's sampleStock, sampleMixed and encCase kinds.

fn stock(arg: &str) -> Stock {
    if arg != "0" {
        return Stock {
            sku: String::new(),
            qty: 0,
            total: 0,
            wide: 0,
            big: Nat::from(0u64),
            tags: Map::new(),
            by_id: Map::new(),
            levels: TreeMap::new(),
            note: None,
            lvl: Level::Low,
        };
    }
    Stock {
        sku: "a-1".to_string(),
        qty: 7,
        total: 250,
        wide: 4_294_967_295,
        big: "1180591620717411303424".parse().expect("a Nat"),
        tags: [("zeta", 1u64), ("alpha", 2), ("Éclair", 3)]
            .into_iter()
            .map(|(k, v)| (k.to_string(), Nat::from(v)))
            .collect(),
        by_id: [(10u64, 65_535u16), (2, 0)].into_iter().map(|(k, v)| (Nat::from(k), v)).collect(),
        levels: TreeMap::of_list([("b", 255u8), ("a", 0)].into_iter().map(|(k, v)| (k.to_string(), v)).collect()),
        note: Some("x\"y\n".to_string()),
        lvl: Level::High,
    }
}

fn event(arg: &str) -> Event {
    match arg {
        "added" => Event::Added { item: stock("0") },
        "bumped" => Event::Bumped { amount: 255 },
        _ => Event::Gone,
    }
}

fn mixed(arg: &str) -> Mixed {
    if arg == "0" {
        Mixed {
            pair: (255, 9_007_199_254_740_991),
            res: Ok(65_535),
            opt: Some(3),
            units: Some(()),
            list: [0u32, 4_294_967_295].into_iter().collect(),
        }
    } else {
        Mixed {
            pair: (0, 0),
            res: Err("bad".to_string()),
            opt: None,
            units: None,
            list: [].into_iter().collect(),
        }
    }
}

fn bytes(arg: &str) -> Bytes {
    if arg == "max" { Bytes { a: 255, b: 65_535, c: 4_294_967_295 } } else { Bytes { a: 0, b: 0, c: 0 } }
}

fn counts(arg: &str) -> Counts {
    if arg == "max" {
        Counts { n: 9_007_199_254_740_991, i: -9_007_199_254_740_991 }
    } else {
        Counts { n: 0, i: 0 }
    }
}

fn dict(arg: &str) -> Dict {
    let pairs: &[(&str, u8)] = if arg == "keys" {
        &[("9", 1), ("10", 2), ("b", 3), ("007", 4), ("-1", 5), ("2147483648", 6)]
    } else {
        &[("b", 1), ("a", 255), ("é", 7)]
    };
    Dict { m: pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect() }
}

/// Runs an encode case: the value that `kind` and `args` name.
fn encode_case(kind: &str, args: &[&str], text: &str) {
    let label = format!("encode {kind} {args:?}");
    let a = args.first().copied().unwrap_or("");
    match kind {
        "stock" => round_trip(&stock_api_codec(), &stock(a), text, &label),
        "event" => round_trip(&event_api_codec(), &event(a), text, &label),
        "mixed" => round_trip(&mixed_api_codec(), &mixed(a), text, &label),
        "bytes" => round_trip(&bytes_api_codec(), &bytes(a), text, &label),
        "counts" => round_trip(&counts_api_codec(), &counts(a), text, &label),
        "dict" => round_trip(&dict_api_codec(), &dict(a), text, &label),
        other => panic!("no Rust builder for {other}"),
    }
}

#[test]
fn api_codecs_agree_with_lean() {
    let vs = vectors("apicodecs.json");
    let cases = vs.as_array().expect("an array of cases");
    assert!(!cases.is_empty(), "no vectors");
    let mut kinds: Vec<String> = Vec::new();
    for v in cases {
        let op = v["op"].as_str().expect("op");
        let json = v["json"].as_str().expect("json");
        match op {
            "encode" => {
                let kind = v["kind"].as_str().expect("kind").to_string();
                let args: Vec<&str> = v["args"].as_array().expect("args").iter().map(|a: &Value| a.as_str().expect("arg")).collect();
                if !kinds.contains(&kind) {
                    kinds.push(kind.clone());
                }
                encode_case(&kind, &args, json);
            }
            "decode" => {
                let typ = v["type"].as_str().expect("type");
                let want = v["value"].as_str().expect("value");
                let got = decode_as(typ, json).unwrap_or_else(|e| panic!("decode {typ} {json}: {e}"));
                assert_eq!(got, want, "decode {typ} {json}");
            }
            "reject" => {
                let typ = v["type"].as_str().expect("type");
                let want = v["error"].as_str().expect("error");
                match decode_as(typ, json) {
                    Ok(_) => panic!("reject {typ} {json}: accepted, want {want:?}"),
                    Err(e) => assert_eq!(e.to_string(), want, "reject {typ} {json}"),
                }
            }
            other => panic!("unknown op {other}"),
        }
    }
    for k in ["stock", "event", "mixed", "bytes", "counts", "dict"] {
        assert!(kinds.iter().any(|x| x == k), "no encode vector of kind {k}");
    }
}

#[test]
fn api_codecs_read_a_raw_lone_surrogate_in_a_map_key_as_u_fffd() {
    // Lean's parser turns a lone surrogate into U+FFFD, escaped or raw. A
    // `&str` cannot hold the raw CESU-8 bytes of a surrogate (a host's
    // `from_utf8_lossy` would replace each byte before the parser sees it),
    // so the raw form here is the replacement character itself, unescaped;
    // the escaped form in the vectors file exercises the parser's own
    // replacement of a lone surrogate.
    let text = "{\"m\":{\"\u{fffd}\":1}}";
    assert_eq!(decode_as("dict", text).expect("decode"), text);
}
