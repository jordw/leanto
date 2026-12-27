//! The generated Rust against Lean's own runs (vectors/consent.json, computed
//! by vectors/Vectors.lean). Fed Lean's responses, the generated workflow
//! takes Lean's steps: each step equals the one that Lean's JSON says.

use consent::examples::consent as w;
use consent::rt::{Array, Nat};

type Step = w::Step<w::State, w::Request, w::Outcome>;

#[test]
fn steps_are_leans() {
    let text = std::fs::read_to_string("../../vectors/consent.json").expect("run apps/consent/run.sh first");
    let vectors = parse(&text);
    let vectors = vectors.list();
    assert!(vectors.len() >= 8, "{} vectors, expected 8 or more", vectors.len());
    for (i, v) in vectors.iter().enumerate() {
        let [_, input, steps] = v.fields(["workflow", "input", "steps"]);
        let mut now = w::start(consent_request(input));
        let steps = steps.list();
        assert!(!steps.is_empty(), "vector {i} has no steps");
        for (k, e) in steps.iter().enumerate() {
            let [want, r] = e.fields(["step", "response"]);
            assert_eq!(now, step(want), "vector {i}, step {k}: the generated code's, and Lean's");
            if matches!(r, Json::Null) {
                assert_eq!(k, steps.len() - 1, "vector {i}: no response to step {k}");
                break;
            }
            let w::Step::Await { state, .. } = now else { panic!("vector {i}: step {k} is done, but Lean has a response to it") };
            now = w::resume(state, &response(r));
        }
    }
}

// ---- the values that Lean's JSON says: a number is a string of digits, a constructor its name as the "tag" before its fields ----

fn step(j: &Json) -> Step {
    match j.tag() {
        "await" => {
            let [state, request] = j.of(["state", "request"]);
            let [r, phase, waiting] = state.fields(["request", "phase", "waiting"]);
            let state = w::State { request: consent_request(r), phase: self::phase(phase), waiting: self::waiting(waiting) };
            w::Step::Await { state, request: self::request(request) }
        }
        "done" => {
            let [result] = j.of(["result"]);
            w::Step::Done { result: outcome(result) }
        }
        other => panic!("step {other}"),
    }
}

fn action(j: &Json) -> w::ActionDesc {
    let [id, kind, target, params, amount, unit, digest] = j.fields(["id", "kind", "target", "params", "amount", "unit", "digest"]);
    w::ActionDesc {
        id: id.text(),
        kind: kind.text(),
        target: target.text(),
        params: params.text(),
        amount: amount.nat(),
        unit: unit.text(),
        digest: digest.text(),
    }
}

fn consent_request(j: &Json) -> w::ConsentRequest {
    let [a, agent_id, requested_at, expires_at, policy] = j.fields(["action", "agentId", "requestedAt", "expiresAt", "policy"]);
    let [low_max, medium_max] = policy.fields(["lowMax", "mediumMax"]);
    w::ConsentRequest {
        action: action(a),
        agent_id: agent_id.text(),
        requested_at: requested_at.nat(),
        expires_at: expires_at.nat(),
        policy: w::Policy { low_max: low_max.nat(), medium_max: medium_max.nat() },
    }
}

fn evidence(j: &Json) -> w::Evidence {
    match j.tag() {
        "userMessage" => {
            let [text] = j.of(["text"]);
            w::Evidence::UserMessage { text: text.text() }
        }
        "reaction" => {
            let [request_id, up] = j.of(["requestId", "up"]);
            w::Evidence::Reaction { request_id: request_id.text(), up: up.bool() }
        }
        "signedLink" => {
            let [request_id, digest, token] = j.of(["requestId", "digest", "token"]);
            w::Evidence::SignedLink { request_id: request_id.text(), digest: digest.text(), token: token.text() }
        }
        "signedLinkChecked" => {
            let [request_id, digest, valid] = j.of(["requestId", "digest", "valid"]);
            w::Evidence::SignedLinkChecked { request_id: request_id.text(), digest: digest.text(), valid: valid.bool() }
        }
        "modelClaim" => {
            let [text] = j.of(["text"]);
            w::Evidence::ModelClaim { text: text.text() }
        }
        other => panic!("evidence {other}"),
    }
}

fn phase(j: &Json) -> w::Phase {
    let seen = || -> Array<w::Evidence> {
        let [xs] = j.of(["evidence"]);
        xs.list().iter().map(evidence).collect::<Vec<_>>().into()
    };
    match j.tag() {
        "pending" => w::Phase::Pending { evidence: seen() },
        "granted" => w::Phase::Granted { evidence: seen() },
        "executed" => w::Phase::Executed { evidence: seen() },
        "denied" => {
            let [reason] = j.of(["reason"]);
            w::Phase::Denied { reason: reason.text() }
        }
        "expired" => {
            let [] = j.of([]);
            w::Phase::Expired
        }
        other => panic!("phase {other}"),
    }
}

fn waiting(j: &Json) -> w::Waiting {
    match j.tag() {
        "asking" => {
            let [] = j.of([]);
            w::Waiting::Asking
        }
        "verifying" => {
            let [pending] = j.of(["pending"]);
            w::Waiting::Verifying { pending: evidence(pending) }
        }
        "executing" => {
            let [] = j.of([]);
            w::Waiting::Executing
        }
        "notifying" => {
            let [o] = j.of(["outcome"]);
            w::Waiting::Notifying { outcome: outcome(o) }
        }
        other => panic!("waiting {other}"),
    }
}

fn request(j: &Json) -> w::Request {
    match j.tag() {
        "askUser" => {
            let [r] = j.of(["request"]);
            w::Request::AskUser { request: consent_request(r) }
        }
        "verifyLink" => {
            let [request_id, digest, token] = j.of(["requestId", "digest", "token"]);
            w::Request::VerifyLink { request_id: request_id.text(), digest: digest.text(), token: token.text() }
        }
        "executeAction" => {
            let [a] = j.of(["action"]);
            w::Request::ExecuteAction { action: action(a) }
        }
        "awaitExecution" => {
            let [action_id] = j.of(["actionId"]);
            w::Request::AwaitExecution { action_id: action_id.text() }
        }
        "notify" => {
            let [message] = j.of(["message"]);
            w::Request::Notify { message: message.text() }
        }
        other => panic!("request {other}"),
    }
}

fn outcome(j: &Json) -> w::Outcome {
    match j.tag() {
        "executedDone" => {
            let [a] = j.of(["action"]);
            w::Outcome::ExecutedDone { action: action(a) }
        }
        "deniedDone" => {
            let [reason] = j.of(["reason"]);
            w::Outcome::DeniedDone { reason: reason.text() }
        }
        "expiredDone" => {
            let [] = j.of([]);
            w::Outcome::ExpiredDone
        }
        "refusedDone" => {
            let [reason] = j.of(["reason"]);
            w::Outcome::RefusedDone { reason: reason.text() }
        }
        other => panic!("outcome {other}"),
    }
}

fn response(j: &Json) -> w::Response {
    match j.tag() {
        "evidenceReceived" => {
            let [ev] = j.of(["ev"]);
            w::Response::EvidenceReceived { ev: evidence(ev) }
        }
        "executeRequested" => {
            let [a, now] = j.of(["action", "now"]);
            w::Response::ExecuteRequested { action: action(a), now: now.nat() }
        }
        "tick" => {
            let [now] = j.of(["now"]);
            w::Response::Tick { now: now.nat() }
        }
        "linkVerdict" => {
            let [valid] = j.of(["valid"]);
            w::Response::LinkVerdict { valid: valid.bool() }
        }
        "actionDone" => {
            let [ok] = j.of(["ok"]);
            w::Response::ActionDone { ok: ok.bool() }
        }
        "notified" => {
            let [] = j.of([]);
            w::Response::Notified
        }
        other => panic!("response {other}"),
    }
}

// ---- the JSON that Lean writes: no number is outside of a string ----

#[derive(Debug)]
enum Json {
    Null,
    Bool(bool),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    /// The members of an object that has these and no others, in this order.
    fn fields<const N: usize>(&self, names: [&str; N]) -> [&Json; N] {
        let Json::Object(members) = self else { panic!("not an object: {self:?}") };
        assert_eq!(members.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(), names, "the fields of {self:?}");
        std::array::from_fn(|i| &members[i].1)
    }

    fn tag(&self) -> &str {
        match self {
            Json::Object(members) => match members.first() {
                Some((k, Json::Text(tag))) if k == "tag" => tag,
                _ => panic!("no tag: {self:?}"),
            },
            _ => panic!("not an object: {self:?}"),
        }
    }

    /// The fields of a constructor: these and no others, after its tag.
    fn of<const N: usize>(&self, names: [&str; N]) -> [&Json; N] {
        let Json::Object(members) = self else { panic!("not an object: {self:?}") };
        assert_eq!(members[1..].iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(), names, "the fields of {self:?}");
        std::array::from_fn(|i| &members[i + 1].1)
    }

    fn list(&self) -> &[Json] {
        let Json::List(xs) = self else { panic!("not a list: {self:?}") };
        xs
    }

    fn text(&self) -> String {
        let Json::Text(s) = self else { panic!("not a string: {self:?}") };
        s.clone()
    }

    fn nat(&self) -> Nat {
        Nat::from(self.text().parse::<u64>().expect("a number"))
    }

    fn bool(&self) -> bool {
        let Json::Bool(b) = self else { panic!("not true or false: {self:?}") };
        *b
    }
}

fn parse(text: &str) -> Json {
    let mut rest = text;
    let v = value(&mut rest);
    assert!(rest.trim_start().is_empty(), "JSON at {rest:.20}");
    v
}

fn take(rest: &mut &str, word: &str) -> bool {
    let at = rest.trim_start();
    *rest = at.strip_prefix(word).unwrap_or(at);
    rest.len() < at.len()
}

fn value(rest: &mut &str) -> Json {
    if take(rest, "{") {
        let mut members = Vec::new();
        while !take(rest, "}") {
            assert!(members.is_empty() || take(rest, ","), "JSON at {rest:.20}");
            let key = string(rest);
            assert!(take(rest, ":"), "JSON at {rest:.20}");
            members.push((key, value(rest)));
        }
        return Json::Object(members);
    }
    if take(rest, "[") {
        let mut xs = Vec::new();
        while !take(rest, "]") {
            assert!(xs.is_empty() || take(rest, ","), "JSON at {rest:.20}");
            xs.push(value(rest));
        }
        return Json::List(xs);
    }
    if take(rest, "null") {
        return Json::Null;
    }
    if take(rest, "true") {
        return Json::Bool(true);
    }
    if take(rest, "false") {
        return Json::Bool(false);
    }
    Json::Text(string(rest))
}

fn string(rest: &mut &str) -> String {
    assert!(take(rest, "\""), "JSON at {rest:.20}");
    let mut out = String::new();
    let mut chars = rest.chars();
    loop {
        match chars.next().expect("a string that ends") {
            '"' => break,
            '\\' => out.push(match chars.next() {
                Some('n') => '\n',
                Some(c @ ('"' | '\\')) => c,
                c => panic!("an escape that isn't in the vectors: {c:?}"),
            }),
            c => out.push(c),
        }
    }
    *rest = chars.as_str();
    out
}
