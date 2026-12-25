//! The generated Rust against Lean's own answers (tests/fixtures/small/Vectors.lean, tests/fixtures/small/SampleVectors.lean).
use leanto_new::rt::{self, Array, Int, List, Map, Nat};
use leanto_new::{cart, consent, flags, money, ops, orset, paxos, raft, semver, validators};
use serde_json::{Value, json};
use std::collections::BTreeSet;

/// To and from Lean's JSON: numbers are strings, lists and pairs are arrays, an object says its constructor in `tag`.
trait Json: Sized {
    fn out(&self) -> Value;
    fn get(v: &Value) -> Self;
}

fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_else(|| panic!("not a string: {v}"))
}

fn items(v: &Value) -> &[Value] {
    v.as_array().unwrap_or_else(|| panic!("not an array: {v}"))
}

macro_rules! number {
    ($($t:ty),*) => {$(impl Json for $t {
        fn out(&self) -> Value { self.to_string().into() }
        fn get(v: &Value) -> Self { text(v).parse().unwrap() }
    })*};
}
number!(Nat, Int, u8, u16, u32, u64);

impl Json for ops::Nat53 {
    fn out(&self) -> Value { json!({"val": self.val.out()}) }
    fn get(v: &Value) -> Self { ops::Nat53 { val: Nat::get(&v["val"]) } }
}
impl Json for ops::Int53 {
    fn out(&self) -> Value { json!({"val": self.val.out()}) }
    fn get(v: &Value) -> Self { ops::Int53 { val: Int::get(&v["val"]) } }
}
impl Json for char {
    fn out(&self) -> Value {
        (*self as u32).to_string().into()
    }
    fn get(v: &Value) -> Self {
        char::from_u32(text(v).parse().unwrap()).unwrap()
    }
}
impl Json for bool {
    fn out(&self) -> Value {
        (*self).into()
    }
    fn get(v: &Value) -> Self {
        v.as_bool().unwrap()
    }
}
impl Json for String {
    fn out(&self) -> Value {
        self.as_str().into()
    }
    fn get(v: &Value) -> Self {
        text(v).to_string()
    }
}
impl<T: Json> Json for Option<T> {
    fn out(&self) -> Value {
        self.as_ref().map_or(Value::Null, Json::out)
    }
    fn get(v: &Value) -> Self {
        if v.is_null() { None } else { Some(T::get(v)) }
    }
}
impl<T: Json> Json for List<T> {
    fn out(&self) -> Value {
        self.iter().map(Json::out).collect()
    }
    fn get(v: &Value) -> Self {
        items(v).iter().map(T::get).collect()
    }
}
impl<T: Json> Json for Vec<T> {
    fn out(&self) -> Value {
        self.iter().map(Json::out).collect()
    }
    fn get(v: &Value) -> Self {
        items(v).iter().map(T::get).collect()
    }
}
impl<T: Json> Json for Array<T> {
    fn out(&self) -> Value {
        self.iter().map(Json::out).collect()
    }
    fn get(v: &Value) -> Self {
        items(v).iter().map(T::get).collect::<Vec<T>>().into()
    }
}
impl<A: Json, B: Json> Json for (A, B) {
    fn out(&self) -> Value {
        json!([self.0.out(), self.1.out()])
    }
    fn get(v: &Value) -> Self {
        (A::get(&v[0]), B::get(&v[1]))
    }
}
impl Json for Map<String, Nat> {
    fn out(&self) -> Value {
        ops::stock_list(self.clone()).out()
    }
    fn get(v: &Value) -> Self {
        items(v).iter().fold(ops::no_stock(), |m, kv| ops::stock(&m, text(&kv[0]).to_string(), Nat::get(&kv[1])))
    }
}

/// `requestId` for `request_id`.
fn camel(s: &str) -> String {
    let mut up = false;
    let mut r = String::new();
    for c in s.trim_end_matches('_').chars() {
        if c == '_' {
            up = true;
        } else {
            r.push(if up { c.to_ascii_uppercase() } else { c });
            up = false;
        }
    }
    r
}
fn low(s: &str) -> String {
    s[..1].to_lowercase() + &s[1..]
}

macro_rules! record {
    ($t:path { $($f:ident),* }) => {
        impl Json for $t {
            fn out(&self) -> Value {
                let mut r = serde_json::Map::new();
                $(r.insert(camel(stringify!($f)), self.$f.out());)*
                r.into()
            }
            fn get(v: &Value) -> Self {
                $t { $($f: Json::get(v.get(camel(stringify!($f))).unwrap_or(&json!("")))),* }
            }
        }
    };
}
macro_rules! union {
    ($($t:ident)::+ [$($g:ty),*] { $($k:ident { $($f:ident),* }),* }) => {
        impl Json for $($t)::+<$($g),*> {
            fn out(&self) -> Value {
                let mut r = serde_json::Map::new();
                match self {
                    $(Self::$k { $($f),* } => {
                        r.insert("tag".into(), low(stringify!($k)).into());
                        $(r.insert(camel(stringify!($f)), $f.out());)*
                    })*
                }
                r.into()
            }
            fn get(v: &Value) -> Self {
                let k = text(&v["tag"]);
                $(if k == low(stringify!($k)) {
                    return Self::$k { $($f: Json::get(&v[camel(stringify!($f))])),* };
                })*
                panic!("no constructor {k}")
            }
        }
    };
}
record!(cart::LineItem { sku, unit_cents, qty });
record!(consent::ActionDesc { id, kind, target, params, amount, unit, digest });
record!(consent::Policy { low_max, medium_max });
record!(consent::ConsentRequest { action, agent_id, requested_at, expires_at, policy });
record!(consent::State { request, phase, waiting });
union!(consent::Evidence [] {
    UserMessage { text }, Reaction { request_id, up }, SignedLink { request_id, digest, token },
    SignedLinkChecked { request_id, digest, valid }, ModelClaim { text } });
union!(consent::Phase [] { Pending { evidence }, Granted { evidence }, Denied { reason }, Expired {}, Executed { evidence } });
union!(consent::Outcome [] { ExecutedDone { action }, DeniedDone { reason }, ExpiredDone {}, RefusedDone { reason } });
union!(consent::Waiting [] { Asking {}, Verifying { pending }, Executing {}, Notifying { outcome } });
union!(consent::Request [] {
    AskUser { request }, VerifyLink { request_id, digest, token }, ExecuteAction { action }, AwaitExecution { action_id },
    Notify { message } });
union!(consent::Step [consent::State, consent::Request, consent::Outcome] { Await { state, request }, Done { result } });
union!(consent::Response [] {
    EvidenceReceived { ev }, ExecuteRequested { action, now }, Tick { now }, LinkVerdict { valid }, ActionDone { ok }, Notified {} });

fn churn(k: usize) -> Map<String, Nat> {
    let mut m = ops::no_stock();
    for i in 0..200 {
        m = ops::stock(&m, (i * k % 211).to_string(), Nat::from_usize(i + 1));
    }
    (0..100).fold(m, |m, i| ops::remove(&m, &(i * k % 211).to_string()))
}

fn tier(s: &str) -> cart::Tier {
    match s {
        "basic" => cart::Tier::Basic,
        "silver" => cart::Tier::Silver,
        "gold" => cart::Tier::Gold,
        _ => panic!("tier {s}"),
    }
}

fn op(f: &str, a: &[Value]) -> Value {
    // the argument at `i`, whatever type the function wants
    fn g<T: Json>(a: &[Value], i: usize) -> T {
        T::get(&a[i])
    }
    let s = |i: usize| text(&a[i]);
    match f {
        "nats" => ops::nats(&g(a, 0), &g(a, 1)).out(),
        "ints" => ops::ints(&g(a, 0), &g(a, 1)).out(),
        "intConv" => ops::int_conv(&g(a, 0), g(a, 1)).out(),
        "u8" => ops::u8(g(a, 0), g(a, 1)).out(),
        "u16" => ops::u16(g(a, 0), g(a, 1)).out(),
        "u32" => ops::u32(g(a, 0), g(a, 1)).out(),
        "u64" => ops::u64(g(a, 0), g(a, 1)).out(),
        "uConv" => ops::u_conv(g(a, 0), &g(a, 1)).out(),
        "strs" => ops::strs(g(a, 0), s(1)).out(),
        "initials" => ops::initials(g(a, 0)).out(),
        "text" => ops::text(g(a, 0), s(1)).out(),
        "splits" => ops::splits(g(a, 0), s(1)).out(),
        "checked" => ops::checked(g(a, 0), &g(a, 1)).out(),
        "narrow" => ops::narrow(g(a, 0)).out(),
        "depth" => ops::depth(s(0)).out(),
        "digits" => ops::digits(s(0)).out(),
        "total" => ops::total(&g(a, 0)).out(),
        "shift" => ops::shift(g(a, 0)).out(),
        "slices" => ops::slices(g(a, 0), &g(a, 1), &g(a, 2), &g(a, 3)).out(),
        "arrs" => ops::arrs(g(a, 0), &g(a, 1), g(a, 2)).out(),
        "noNats" => ops::no_nats().out(),
        "sumDown" => ops::sum_down(g(a, 0), g(a, 1)).out(),
        "bigSum" => ops::big_sum().out(),
        "mulN53" => ops::mul_n53(&g::<Nat>(a, 0), g(a, 1)).out(),
        "addN53" => ops::add_n53(g(a, 0), g(a, 1)).out(),
        "mulI53" => ops::mul_i53(g(a, 0), g(a, 1)).out(),
        "cmp53" => ops::cmp53(g(a, 0), g(a, 1)).out(),
        "bigMap" => ops::big_map().out(),
        "bigFilter" => ops::big_filter().out(),
        "bigFoldr" => ops::big_foldr().out(),
        "bigAppend" => ops::big_append().out(),
        "bigFlatMap" => ops::big_flat_map().out(), "bigSumR" => ops::big_sum_r().out(), "bigDblR" => ops::big_dbl_r().out(), "bigFilterR" => ops::big_filter_r().out(), "bigIdsR" => ops::big_ids_r().out(), "bigCountR" => ops::big_count_r().out(), "bigPickR" => ops::big_pick_r().out(),
        "bigStock" => ops::big_stock(g(a, 0)).out(),
        "stockUp" => ops::stock_up(g(a, 0)).out(),
        "notes" => ops::notes(g(a, 0)).out(),
        "lists" => ops::lists(g(a, 0), g(a, 1)).out(),
        "arrays" => ops::arrays(&g::<Vec<Nat>>(a, 0)).out(),
        "churn" => churn(s(0).parse().unwrap()).out(),
        "stockTotal" => ops::stock_total(g(a, 0)).out(),
        "stock" => ops::stock(&g(a, 0), g(a, 1), g(a, 2)).out(),
        "stockList" => ops::stock_list(g(a, 0)).out(),
        "remove" => ops::remove(&g(a, 0), s(1)).out(),
        "subtotal" => cart::subtotal(g(a, 0)).out(),
        "tierPct" => cart::tier_pct(tier(s(0))).out(),
        "parse" => money::parse(s(0)).out(),
        "format" => money::format(&g(a, 0)).out(),
        "convertCents" => money::convert_cents(&g(a, 0), &g(a, 1)).out(),
        "percentOf" => money::percent_of(&g(a, 0), &g(a, 1)).out(),
        "splitCharge" => money::split_charge(&g(a, 0), &g(a, 1)).out(),
        "chargeRemainder" => money::charge_remainder(&g(a, 0), &g(a, 1)).out(),
        "centsAdd" => money::cents_add(&g(a, 0), &g(a, 1)).out(),
        "roundDiv" => money::round_div(&g(a, 0), &g(a, 1)).out(),
        "ledgerBalance" => money::ledger_balance(g(a, 0)).out(),
        "luhnValid" => validators::luhn_valid(s(0)).out(),
        "luhnCheckDigit" => validators::luhn_check_digit(s(0)).out(),
        "ibanValid" => validators::iban_valid(s(0)).out(),
        "ibanCheckDigits" => validators::iban_check_digits(s(0), s(1)).out(),
        "fitsI8" => validators::fits_i8(&g(a, 0)).out(),
        "fitsI16" => validators::fits_i16(&g(a, 0)).out(),
        "fitsI32" => validators::fits_i32(&g(a, 0)).out(),
        "parseInt64" => validators::parse_int64(s(0)).out(),
        "parseI8" => validators::parse_i8(s(0)).out(),
        "parseI16" => validators::parse_i16(s(0)).out(),
        "parseI32" => validators::parse_i32(s(0)).out(),
        "wireCount" => validators::wire_count(s(0)).out(),
        "byteChecksum" => validators::byte_checksum(s(0)).out(),
        "frameValid" => validators::frame_valid(&g(a, 0), &g(a, 1), s(2)).out(),
        "fnv1a" => flags::fnv1a(s(0)).out(),
        "bucket" => flags::bucket(g(a, 0), s(1)).out(),
        "inRollout" => flags::in_rollout(g(a, 0), s(1), &g(a, 2)).out(),
        "roundTrip" => semver::version_parse(s(0)).map(|v| semver::version_to_string(&v)).out(),
        "compare" => {
            let v = |i| semver::version_parse(s(i)).unwrap();
            low(&format!("{:?}", semver::version_compare(&v(0), &v(1)))).into()
        }
        "satisfies" => semver::satisfies(s(0), &semver::version_parse(s(1)).unwrap()).out(),
        "paxos" => {
            let cfg = paxos::Config { size: g(a, 0), drop_pct: g(a, 1), timeout_pct: g(a, 2) };
            let c = paxos::simulate(&cfg, g(a, 3), g(a, 4));
            json!([paxos::cluster_chosen(&c).out(), paxos::cluster_agrees(&c), c.steps.out(), c.delivered.out(), c.dropped.out(),
                c.inflight.iter().count().to_string(), c.seed.out()])
        }
        "orset" => {
            let ops: Vec<orset::Op> = items(&a[1])
                .iter()
                .map(|o| match text(&o[0]) {
                    "0" => orset::Op::Add { replica: Json::get(&o[1]), elem: Json::get(&o[3]) },
                    "1" => orset::Op::Remove { replica: Json::get(&o[1]), elem: Json::get(&o[3]) },
                    _ => orset::Op::Merge { dst: Json::get(&o[1]), src: Json::get(&o[2]) },
                })
                .collect();
            fn size<T>(s: &rt::Set<T>) -> Value {
                if s.tree.is_empty() { "0".into() } else { s.tree.node().size.out() }
            }
            orset::run(g(a, 0), ops)
                .iter()
                .map(|r| {
                    let s = &r.state;
                    json!([orset::elements(&orset::state_elements(s)).out(), size(&s.adds), size(&s.removed), orset::state_contains(s, "e3")])
                })
                .collect()
        }
        "raft" => {
            let n = |x: u64| Nat::from(x);
            let cfg = raft::Config { size: g(a, 0), timeout_pct: n(4), heartbeat_pct: n(12), client_pct: n(6), crash_pct: n(2),
                partition_pct: n(2), drop_pct: g(a, 1), dup_pct: n(5) };
            let c = raft::simulate(&cfg, g(a, 2), g(a, 3));
            let committed: Value = c.committed.iter().map(|e| json!([e.term.out(), e.cmd])).collect();
            let nodes: Value = c.nodes.iter().map(|x| json!([x.current_term.out(), x.log.len().to_string(), x.commit_index.out()])).collect();
            json!([raft::cluster_leaders(&c).out(), committed, nodes, raft::cluster_election_safety(&c), raft::cluster_log_matching(&c),
                raft::cluster_state_machine_safety(&c), raft::cluster_leader_completeness(&c), c.delivered.out(), c.dropped.out(),
                c.duplicated.out(), c.crashes.out(), c.partitions.out(), c.requests.out(), c.seed.out()])
        }
        _ => panic!("no function {f}"),
    }
}

/// What rt.rs does with lists, against vectors: many lists that share elements, each changed at random.
fn lists() {
    let mut seed = 1u64;
    let mut rand = |n: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    let mut all: Vec<(List<u64>, Vec<u64>)> = vec![(List::new(), vec![]); 8];
    for step in 0..200_000u64 {
        let (i, j) = (rand(8), rand(8));
        let (l, v) = if rand(3) == 0 { all[i].clone() } else { std::mem::take(&mut all[i]) };
        all[j] = match rand(8) {
            0..=3 if v.len() < 40 => (rt::cons(step, l), [vec![step], v].concat()),
            4 | 5 if !v.is_empty() => (l.tail(), v[1..].to_vec()),
            6 => (rt::reverse(l), v.into_iter().rev().collect()),
            7 if v.len() < 40 => {
                let (m, w) = all[j].clone();
                (rt::reverse_onto(l, m), v.into_iter().rev().chain(w).collect())
            }
            _ => (l, v),
        };
        for (l, v) in &all {
            assert!(l.iter().eq(v) && l.is_empty() == v.is_empty() && l.ends_at(v.len()));
            assert!(v.is_empty() || *l.head() == v[0]);
        }
        let ((l, v), (m, w)) = (&all[i], &all[j]);
        assert!((l == m) == (v == w) && (0..v.len()).all(|k| *l.nth(k) == v[k] && !l.ends_at(k)));
        assert!(rt::list_of(&rt::array(l)) == *l);
    }
}

struct Tally {
    all: usize,
    bad: usize,
}

impl Tally {
    fn check(&mut self, what: &str, got: Value, want: &Value) {
        self.all += 1;
        if got != *want {
            self.bad += 1;
            if self.bad <= 5 {
                println!("DIFF {what}\n got {got}\nLean {want}");
            }
        }
    }
}

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let read = |f: &str| -> Value { serde_json::from_str(&std::fs::read_to_string(format!("{dir}/{f}.json")).unwrap()).unwrap() };
    let mut t = Tally { all: 0, bad: 0 };
    let mut names = BTreeSet::new();
    let rows = read("ops");
    for row in items(&rows) {
        names.insert(text(&row[0]));
        t.check(&format!("{} {}", row[0], row[1]), op(text(&row[0]), items(&row[1])), &row[2]);
    }
    println!("{} of {} agree with Lean, {} functions", t.all - t.bad, t.all, names.len());
    // Lists fixture against Lean's answers (boundary wrappers are trusted code).
    {
        use ops::*;
        let n = |v: u64| Nat::from(v);
        assert_eq!(total_bag(&Bag { items: vec![n(1), n(2), n(3)].into(), label: "x".to_string() }), n(6));
        assert_eq!(total_bag(&Bag { items: vec![].into(), label: String::new() }), n(0));
        let bag = bag_of(vec![n(4), n(5)], "y".to_string());
        assert_eq!(bag.label, "y");
        assert_eq!(bag.items, vec![n(4), n(5)].into());
        assert_eq!(shifted(vec![(n(10), vec![n(1), n(2)].into()), (n(100), vec![n(3)].into())]), vec![n(11), n(12), n(103)]);
        assert!(shifted(vec![]).is_empty());
        assert_eq!(sum_opt(&Some(vec![n(1), n(2)].into())), n(3));
        assert_eq!(sum_opt(&None), n(0));
        assert_eq!(cmd_size(&Cmd::Login { sessions: Some(vec!["a".to_string(), "b".to_string()].into()) }), n(2));
        assert_eq!(cmd_size(&Cmd::Login { sessions: None }), n(0));
        assert_eq!(cmd_size(&Cmd::Ping), n(1));
        assert_eq!(cmd_size(&Cmd::Store { inner: Inner { tags: vec!["x".to_string(), "y".to_string()].into(), n: n(2) } }), n(4));
        assert!(matches!(cmd_of(&n(0)), Cmd::Ping));
        assert!(matches!(cmd_of(&n(5)), Cmd::Login { sessions: Some(ref v) } if v.len() == 2));
        let inn = inner_of(vec!["t".to_string()], n(3));
        assert_eq!(inn.tags, vec!["t".to_string()].into());
        assert_eq!(inn.n, n(3));
        assert!(matches!(wrap_cmd(Inner { tags: vec!["x".to_string()].into(), n: n(2) }), Cmd::Store { inner } if inner.n == n(2)));
        assert_eq!(cmd_total(&Cmd::Ping), n(4));
    }

    let mut u = Tally { all: 0, bad: 0 };
    let data = read("samples");
    for row in items(&data["rows"]) {
        u.check(&format!("{} {}", row[0], row[1]), op(text(&row[0]), items(&row[1])), &row[2]);
    }
    let mut asked = BTreeSet::new();
    for run in items(&data["runs"]) {
        let mut responses = items(&run["responses"]).iter();
        let mut s = consent::start(Json::get(&run["request"]));
        for want in items(&run["steps"]) {
            let got = s.out();
            asked.insert(got["request"]["tag"].as_str().unwrap_or("done").to_string());
            u.check("consent", got, want);
            let consent::Step::Await { state, .. } = s else { break };
            let Some(r) = responses.next() else { break };
            s = consent::resume(state, &Json::get(r));
        }
    }
    println!("{} of {} sample answers agree with Lean; consent asked for: {asked:?}", u.all - u.bad, u.all);

    // a list as long as this one is compared, printed and dropped without a call for each element
    let long = || (0..1_000_000u64).collect::<List<u64>>();
    let (a, b) = (long(), long());
    assert!(a == b && a != a.clone().tail() && a.clone().tail() != a && format!("{a:?}").len() > 1_000_000);
    assert!(rt::reverse(rt::reverse(a.clone())) == b && rt::reverse(rt::reverse(a)) == b);
    lists();
    if t.bad + u.bad > 0 {
        std::process::exit(1);
    }
}
