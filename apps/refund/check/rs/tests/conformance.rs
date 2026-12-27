//! The generated Rust against Lean's own runs (vectors/refund.json, computed
//! by vectors/Vectors.lean). Fed Lean's responses, the generated workflow
//! takes Lean's steps: each step, written as Lean writes it, is Lean's text.

use refund::refund::workflow as w;
use refund::rt::Nat;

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

fn check_steps(i: usize, line: &str) {
    let input = field(line, "input");
    let request = w::RefundRequest {
        refund_id: text(input, "refundId"),
        payment_id: text(input, "paymentId"),
        amount_cents: nat(input, "amountCents"),
        reason: text(input, "reason"),
    };
    let mut step = match text(line, "workflow").as_str() {
        "Refund.workflow" => w::start(request),
        "Refund.reconciliation" => w::reconcile(request),
        other => panic!("vector {i}: workflow {other}"),
    };
    let steps = elements(field(line, "steps"));
    for (k, e) in steps.iter().enumerate() {
        assert_eq!(step_json(&step), field(e, "step"), "vector {i}, step {k}");
        let r = field(e, "response");
        if r == "null" {
            assert_eq!(k, steps.len() - 1, "vector {i}: no response to step {k}");
            break;
        }
        let w::Step::Await { state, .. } = step else { panic!("vector {i}: step {k} is done, but Lean has a response to it") };
        step = w::resume(state, &response(r));
    }
}

#[test]
fn steps_are_leans() {
    let traces = vector_traces();
    for w in ["Refund.workflow", "Refund.reconciliation"] {
        assert!(traces.iter().any(|t| text(t, "workflow") == w), "no run of {w}");
    }
    for (i, line) in traces.iter().enumerate() {
        check_steps(i, line);
    }
}

// ---- what Lean writes for a value: a number as a string of digits, a constructor's name as the "tag" before its fields ----

fn quoted(s: impl std::fmt::Display) -> String {
    let s = s.to_string();
    assert!(!s.contains(|c: char| c < ' ' || c == '"' || c == '\\'), "text that JSON escapes: {s}");
    format!("\"{s}\"")
}

fn object(members: &[(&str, String)]) -> String {
    let members: Vec<String> = members.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    format!("{{{}}}", members.join(","))
}

fn step_json(s: &w::Step<w::State, w::Request, w::Outcome>) -> String {
    match s {
        w::Step::Await { state, request } => {
            object(&[("tag", quoted("await")), ("state", state_json(state)), ("request", request_json(request))])
        }
        w::Step::Done { result } => object(&[("tag", quoted("done")), ("result", outcome_json(result))]),
    }
}

fn state_json(s: &w::State) -> String {
    let r = &s.request;
    let request = object(&[
        ("refundId", quoted(&r.refund_id)),
        ("paymentId", quoted(&r.payment_id)),
        ("amountCents", quoted(&r.amount_cents)),
        ("reason", quoted(&r.reason)),
    ]);
    let waiting = match &s.waiting {
        w::Waiting::Payment => object(&[("tag", quoted("payment"))]),
        w::Waiting::Provider { attempt } => object(&[("tag", quoted("provider")), ("attempt", quoted(attempt))]),
        w::Waiting::Backoff { attempt } => object(&[("tag", quoted("backoff")), ("attempt", quoted(attempt))]),
        w::Waiting::Record { provider_ref } => object(&[("tag", quoted("record")), ("providerRef", quoted(provider_ref))]),
        w::Waiting::Reconcile => object(&[("tag", quoted("reconcile"))]),
        w::Waiting::Lookup => object(&[("tag", quoted("lookup"))]),
        w::Waiting::Notify { outcome } => object(&[("tag", quoted("notify")), ("outcome", outcome_json(outcome))]),
    };
    object(&[("request", request), ("customer", quoted(&s.customer)), ("waiting", waiting)])
}

fn request_json(r: &w::Request) -> String {
    match r {
        w::Request::LoadPayment { payment_id } => object(&[("tag", quoted("loadPayment")), ("paymentId", quoted(payment_id))]),
        w::Request::ProviderRefund { payment_id, amount_cents, idempotency_key } => object(&[
            ("tag", quoted("providerRefund")),
            ("paymentId", quoted(payment_id)),
            ("amountCents", quoted(amount_cents)),
            ("idempotencyKey", quoted(idempotency_key)),
        ]),
        w::Request::Sleep { ms } => object(&[("tag", quoted("sleep")), ("ms", quoted(ms))]),
        w::Request::RecordRefund { refund_id, payment_id, amount_cents, provider_ref } => object(&[
            ("tag", quoted("recordRefund")),
            ("refundId", quoted(refund_id)),
            ("paymentId", quoted(payment_id)),
            ("amountCents", quoted(amount_cents)),
            ("providerRef", quoted(provider_ref)),
        ]),
        w::Request::FindRefund { idempotency_key } => {
            object(&[("tag", quoted("findRefund")), ("idempotencyKey", quoted(idempotency_key))])
        }
        w::Request::Notify { customer, message } => {
            object(&[("tag", quoted("notify")), ("customer", quoted(customer)), ("message", quoted(message))])
        }
    }
}

fn outcome_json(o: &w::Outcome) -> String {
    match o {
        w::Outcome::Refunded { provider_ref } => object(&[("tag", quoted("refunded")), ("providerRef", quoted(provider_ref))]),
        w::Outcome::Rejected { reason } => object(&[("tag", quoted("rejected")), ("reason", quoted(reason))]),
        w::Outcome::Failed { reason } => object(&[("tag", quoted("failed")), ("reason", quoted(reason))]),
        w::Outcome::Unsettled { reason } => object(&[("tag", quoted("unsettled")), ("reason", quoted(reason))]),
    }
}

// ---- Lean's responses ----

fn text(object: &str, key: &str) -> String {
    let raw = field(object, key);
    let s = raw.trim_matches('"').to_string();
    assert_eq!(quoted(&s), raw, "not a string");
    s
}

fn nat(object: &str, key: &str) -> Nat {
    Nat::from(text(object, key).parse::<u64>().expect("a number"))
}

fn response(r: &str) -> w::Response {
    match text(r, "tag").as_str() {
        "payment" => {
            let p = field(r, "payment");
            let payment = (p != "null").then(|| w::Payment {
                id: text(p, "id"),
                customer: text(p, "customer"),
                amount_cents: nat(p, "amountCents"),
                refunded_cents: nat(p, "refundedCents"),
            });
            w::Response::Payment { payment }
        }
        "provider" => w::Response::Provider { result: provider_result(field(r, "result")) },
        "timerFired" => w::Response::TimerFired,
        "recorded" => w::Response::Recorded,
        "lookup" => w::Response::Lookup { result: lookup(field(r, "result")) },
        "notified" => w::Response::Notified,
        other => panic!("response {other}"),
    }
}

fn provider_result(r: &str) -> w::ProviderResult {
    match text(r, "tag").as_str() {
        "accepted" => w::ProviderResult::Accepted { ref_: text(r, "ref") },
        "declined" => w::ProviderResult::Declined { reason: text(r, "reason") },
        "unavailable" => w::ProviderResult::Unavailable,
        other => panic!("result {other}"),
    }
}

fn lookup(r: &str) -> w::Lookup {
    match text(r, "tag").as_str() {
        "found" => w::Lookup::Found { ref_: text(r, "ref") },
        "absent" => w::Lookup::Absent,
        "unavailable" => w::Lookup::Unavailable,
        other => panic!("lookup {other}"),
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
