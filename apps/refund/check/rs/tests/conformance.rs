//! The generated Rust against Lean's own runs (vectors/refund.json, computed
//! by vectors/Vectors.lean). Fed Lean's responses, the generated workflow
//! takes Lean's steps, and the trace it writes is Lean's trace text, byte for
//! byte. Rust has no generated trace recorder, so the trace is assembled here
//! in the format Lean writes (docs/workflows.md, "Recording traces in the host").

use refund::lean::{leanto_step_codec, LeantoStep};
use refund::refund::workflow as w;

const VECTORS: &str = "../../vectors/refund.json";

/// The traces of vectors/refund.json: Lean writes one per line, between the array's brackets.
fn vector_traces() -> Vec<String> {
    let text = std::fs::read_to_string(VECTORS).expect("run apps/refund/run.sh first");
    let traces: Vec<String> = text
        .lines()
        .map(|l| l.strip_suffix(',').unwrap_or(l))
        .filter(|l| l.starts_with('{'))
        .map(str::to_string)
        .collect();
    for l in &traces {
        assert!(l.ends_with('}'), "a vector that is not one trace on one line: {l}");
    }
    assert!(traces.len() > 40, "{} vectors, expected more than 40", traces.len());
    traces
}

/// Runs the generated workflow on a vector's input and responses, and writes the trace as Lean does.
fn record_trace(line: &str) -> String {
    let input = w::refund_request_codec().decode(field(line, "input")).expect("input");
    let step_c = leanto_step_codec(w::state_codec(), w::request_codec(), w::outcome_codec());
    let resp_c = w::response_codec();
    let mut out = String::from("{\"workflow\":\"Refund.workflow\",\"input\":");
    out += &w::refund_request_codec().encode(&input);
    out += ",\"steps\":[";
    let mut step = w::start(input.clone());
    let steps = elements(field(line, "steps"));
    for (k, e) in steps.iter().enumerate() {
        if k > 0 {
            out += ",";
        }
        out += "{\"step\":";
        out += &step_c.encode(&step);
        out += ",\"response\":";
        let response = field(e, "response");
        if response == "null" {
            out += "null}";
            break;
        }
        let state = match step {
            LeantoStep::Await { state, .. } => state,
            LeantoStep::Done { .. } => panic!("step {k} is done, but Lean recorded a response after it"),
        };
        let r = resp_c.decode(response).expect("response");
        out += &resp_c.encode(&r);
        out += "}";
        step = w::resume(state, r);
    }
    out + "]}"
}

#[test]
fn traces_are_leans() {
    let traces = vector_traces();
    for (i, line) in traces.iter().enumerate() {
        let got = record_trace(line);
        assert_eq!(&got, line, "vector {i} differs from Lean's trace text");
    }
}

// ---- raw JSON spans: each member's bytes as Lean wrote them, without parsing ----

/// The raw text of member `key` of the JSON object `object`.
fn field<'a>(object: &'a str, key: &str) -> &'a str {
    members(object)
        .into_iter()
        .find(|(k, _)| *k == key)
        .map(|(_, v)| v)
        .unwrap_or_else(|| panic!("no field {key} in {object}"))
}

/// The raw text of each element of the JSON array `array`.
fn elements(array: &str) -> Vec<&str> {
    members(array).into_iter().map(|(_, v)| v).collect()
}

/// The members of a JSON object or array as (key, raw value) pairs, in order
/// (the key is empty for an array element).
fn members(text: &str) -> Vec<(&str, &str)> {
    let b = text.as_bytes();
    let object = b[0] == b'{';
    let end = text.len() - 1;
    let mut out = Vec::new();
    let mut i = 1;
    loop {
        i = skip_ws(b, i);
        if i >= end {
            break;
        }
        let mut key = "";
        if object {
            let ke = string_end(b, i);
            key = &text[i + 1..ke - 1];
            i = skip_ws(b, ke);
            assert_eq!(b[i], b':', "expected ':' in {text}");
            i = skip_ws(b, i + 1);
        }
        let ve = value_end(b, i);
        out.push((key, &text[i..ve]));
        i = skip_ws(b, ve);
        if i < end && b[i] == b',' {
            i += 1;
        }
    }
    out
}

fn skip_ws(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && b[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

/// The index just after the string that starts at `i` (a quote).
fn string_end(b: &[u8], i: usize) -> usize {
    let mut j = i + 1;
    while b[j] != b'"' {
        j += if b[j] == b'\\' { 2 } else { 1 };
    }
    j + 1
}

/// The index just after the JSON value that starts at `i`.
fn value_end(b: &[u8], i: usize) -> usize {
    if b[i] == b'"' {
        return string_end(b, i);
    }
    if b[i] != b'{' && b[i] != b'[' {
        let mut j = i;
        while j < b.len() && !b",}] \t\r\n".contains(&b[j]) {
            j += 1;
        }
        return j;
    }
    let mut depth = 0i32;
    let mut j = i;
    loop {
        match b[j] {
            b'"' => j = string_end(b, j),
            c => {
                if c == b'{' || c == b'[' {
                    depth += 1;
                }
                if c == b'}' || c == b']' {
                    depth -= 1;
                }
                j += 1;
                if depth == 0 {
                    return j;
                }
            }
        }
    }
}
