//! Fixtures.Recorder (`Fixtures/Recorder.lean`): the generated trace
//! recorders against Lean's own traces (`tests/vectors/recorder.json`, from
//! `tests/vectors/Recorder.lean`): fed Lean's input and responses, each
//! recorder must write Lean's raw line, byte for byte -- escapes (quote,
//! backslash, newline, tab, U+0001, non-BMP), Int/Float values, and the
//! boxed Option/Unit responses included. The expected text is the raw line
//! Lean wrote, never a re-encoding of the parsed value.

use fixtures::fixtures::recorder as rec;
use fixtures::lean::LeantoStep;
use fixtures::rt;

fn traces() -> Vec<String> {
    let path = format!("{}/../vectors/recorder.json", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let traces: Vec<String> = text
        .lines()
        .map(|l| l.strip_suffix(',').unwrap_or(l))
        .filter(|l| l.starts_with('{'))
        .map(str::to_string)
        .collect();
    for l in &traces {
        assert!(l.ends_with('}'), "a trace that is not one trace on one line: {l}");
    }
    assert_eq!(traces.len(), 6, "expected Lean's 6 recorder traces");
    traces
}

/// The response inside Lean's boxing (`{"some": …}` for a nullable response).
fn unboxed(raw: &str) -> &str {
    if raw.starts_with('{') {
        field(raw, "some")
    } else {
        raw
    }
}

#[test]
fn recorder_traces_are_leans() {
    let opt = rt::option_codec(rt::string_codec());
    for (i, line) in traces().iter().enumerate() {
        let workflow = field(line, "workflow");
        let workflow = &workflow[1..workflow.len() - 1];
        let steps = elements(field(line, "steps"));
        if workflow == "Fixtures.Recorder.echoWorkflow" {
            let input = rec::echo_input_codec().decode(field(line, "input")).expect("input");
            let mut run = rec::echo_workflow_recorder();
            let mut step = run.start(input);
            for (k, e) in steps.iter().enumerate() {
                let raw = field(e, "response");
                if raw == "null" {
                    break;
                }
                let state = match step {
                    LeantoStep::Await { state, .. } => state,
                    LeantoStep::Done { .. } => panic!("trace {i} step {k} is done, but Lean recorded a response"),
                };
                let r = opt.decode(unboxed(raw)).expect("response");
                step = run.resume(state, r);
            }
            assert_eq!(run.text(), *line, "trace {i} differs from Lean's trace text");
        } else {
            assert_eq!(workflow, "Fixtures.Recorder.tickWorkflow", "trace {i}");
            let input = rec::tick_input_codec().decode(field(line, "input")).expect("input");
            let mut run = rec::tick_workflow_recorder();
            let mut step = run.start(input);
            for (k, e) in steps.iter().enumerate() {
                let raw = field(e, "response");
                if raw == "null" {
                    break;
                }
                let state = match step {
                    LeantoStep::Await { state, .. } => state,
                    LeantoStep::Done { .. } => panic!("trace {i} step {k} is done, but Lean recorded a response"),
                };
                rt::unit_codec().decode(unboxed(raw)).expect("response");
                step = run.resume(state, ());
            }
            assert_eq!(run.text(), *line, "trace {i} differs from Lean's trace text");
        }
    }
}

// ---- raw JSON spans: each member's bytes as Lean wrote them, without parsing ----

fn field<'a>(object: &'a str, key: &str) -> &'a str {
    members(object)
        .into_iter()
        .find(|(k, _)| *k == key)
        .map(|(_, v)| v)
        .unwrap_or_else(|| panic!("no field {key} in {object}"))
}

fn elements(array: &str) -> Vec<&str> {
    members(array).into_iter().map(|(_, v)| v).collect()
}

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

fn string_end(b: &[u8], i: usize) -> usize {
    let mut j = i + 1;
    while b[j] != b'"' {
        j += if b[j] == b'\\' { 2 } else { 1 };
    }
    j + 1
}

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
