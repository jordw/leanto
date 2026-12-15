//! JSON codecs (docs/design.md §3.5; port of tests/ts/codec.test.ts) against
//! Lean's own encoding: every case of tests/vectors/codecs.json (from
//! tests/vectors/Codecs.lean, written by `Leanto.EncodeJson`) is computed again
//! here from its kind and args; the generated codec must decode Lean's JSON to
//! that value, and encode the value to Lean's JSON text exactly. Then round
//! trips over random values, and decoders' errors on malformed input.

use std::collections::BTreeSet;
use std::fmt::Debug;

use fixtures::examples::cart::{LineItem, Tier, line_item_codec, tier_codec};
use fixtures::examples::or_set::{Op as OrOp, State, Tag, replica_codec, run as orset_run, state_codec};
use fixtures::examples::paxos as paxos;
use fixtures::examples::raft as raft;
use fixtures::examples::semver::{version_codec, version_parse};
use fixtures::fixtures::bounded::{Lease, lease_codec};
use fixtures::fixtures::classes::{Money, money_codec, order};
use fixtures::fixtures::lib::{Order, order_codec, split};
use fixtures::fixtures::generic_option::{holder_at_option_t_codec, holder_of_opts, mk_holder, parse_opts};
use fixtures::fixtures::json_names;
use fixtures::fixtures::nested_option::{mk_slots, parse_nested, slots_codec};
use fixtures::fixtures::regress::{self, Labeled, Wide, bump_a, labeled_codec, mk_item, narrow, narrow_codec, odd_codec, odd_sample, wide_codec, widths};
use fixtures::fixtures::semantics::{self, Color, Suit, color_codec, suit_codec};
use fixtures::fixtures::trees;
use fixtures::fixtures::spike::{Pair, Shape, pair_codec, pos_nat_codec, pos_nat_one, shape_codec, swap};
use fixtures::lean::ordering_codec;
use fixtures::rt::{self, Codec, DecodeError, Int, List, Map, Nat};
use leanto_rs_tests::{int, nat, nats, s, vectors};

/// A check of one vector: decode Lean's text to the expected value, encode
/// that value to Lean's text, and re-encode the decoded value.
type Case = Box<dyn Fn(&str, &str)>;

fn c<T: PartialEq + Debug + 'static>(codec: Codec<T>, value: T) -> Case {
    Box::new(move |json: &str, label: &str| {
        let back = codec.decode(json).unwrap_or_else(|e| panic!("{label}: decode failed: {e}"));
        assert_eq!(back, value, "{label}: decode(Lean's JSON) differs");
        assert_eq!(codec.encode(&value), json, "{label}: encode differs");
        assert_eq!(codec.encode(&back), json, "{label}: encode ∘ decode differs");
    })
}

fn paxos_cfg(i: usize) -> paxos::Config {
    let (size, drop_pct, timeout_pct) = [(3, 0, 2), (5, 10, 5), (7, 30, 10)][i];
    paxos::Config { size: Nat::from(size), drop_pct: Nat::from(drop_pct), timeout_pct: Nat::from(timeout_pct) }
}

fn raft_cfg(i: usize) -> raft::Config {
    let n = Nat::from;
    match i {
        0 => raft::Config {
            size: n(3), timeout_pct: n(3), heartbeat_pct: n(10), client_pct: n(8),
            crash_pct: n(0), partition_pct: n(0), drop_pct: n(0), dup_pct: n(0),
        },
        _ => raft::Config {
            size: n(5), timeout_pct: n(3), heartbeat_pct: n(8), client_pct: n(5),
            crash_pct: n(1), partition_pct: n(1), drop_pct: n(10), dup_pct: n(5),
        },
    }
}

fn orset_ops() -> Vec<OrOp> {
    let add = |r: u64, e: &str| OrOp::Add { replica: Nat::from(r), elem: e.to_string() };
    let remove = |r: u64, e: &str| OrOp::Remove { replica: Nat::from(r), elem: e.to_string() };
    let merge = |d: u64, s: u64| OrOp::Merge { dst: Nat::from(d), src: Nat::from(s) };
    vec![
        add(0, "a"), add(1, "b"), add(0, "𝄞"), remove(0, "a"), merge(1, 0), add(2, "é"),
        merge(2, 1), remove(2, "b"), add(1, "a"), merge(0, 2),
    ]
}

fn wide() -> Wide {
    Wide { a: Nat::from(1), b: Nat::from(2), c: Nat::from(3) }
}

fn strs(xs: &[&str]) -> List<String> {
    xs.iter().map(|x| x.to_string()).collect()
}

fn ints(xs: &[&str]) -> List<Int> {
    xs.iter().map(|x| int(x)).collect()
}

/// The value of a vector, from its kind and args, with its codec.
fn case(kind: &str, args: &[String]) -> Option<Case> {
    let arg = |i: usize| args[i].as_str();
    let paxos_step = || rt::prod_codec(paxos::node_codec(), rt::list_codec(paxos::packet_codec()));
    let raft_step = || rt::prod_codec(raft::node_codec(), rt::list_codec(raft::packet_codec()));
    Some(match kind {
        "paxos.simulate" => c(
            paxos::cluster_codec(),
            paxos::simulate(&paxos_cfg(arg(0).parse().unwrap()), arg(1).parse().unwrap(), nat(arg(2))),
        ),
        "raft.simulate" => c(
            raft::cluster_codec(),
            raft::simulate(&raft_cfg(arg(0).parse().unwrap()), arg(1).parse().unwrap(), nat(arg(2))),
        ),
        "paxos.step.propose" => c(
            paxos_step(),
            paxos::step(paxos::node_init(Nat::from(1), nats(&[0, 2])), paxos::Event::Propose { v: "v\"1\"".to_string() }),
        ),
        "paxos.step.timeout" => {
            c(paxos_step(), paxos::step(paxos::node_init(Nat::from(1), nats(&[0, 2])), paxos::Event::Timeout))
        }
        "raft.step.timeout" => {
            c(raft_step(), raft::step(raft::node_init(Nat::from(1), nats(&[0, 2])), raft::Event::ElectionTimeout))
        }
        "raft.step.request" => c(
            raft_step(),
            raft::step(raft::node_init(Nat::from(1), nats(&[0, 2])), raft::Event::ClientRequest { cmd: "set x".to_string() }),
        ),
        "orset.run" => {
            let ops: List<OrOp> = orset_ops().into_iter().take(arg(0).parse().unwrap()).collect();
            c(rt::list_codec(replica_codec()), orset_run(&Nat::from(3), ops))
        }
        "semver.parse" => c(rt::option_codec(version_codec()), version_parse(arg(0))),
        "cart.items" => c(
            rt::list_codec(line_item_codec()),
            List::from(vec![
                LineItem { sku: "a-1".to_string(), unit_cents: Nat::from(250), qty: Nat::from(3) },
                LineItem { sku: String::new(), unit_cents: Nat::from(0), qty: nat("18446744073709551616") },
            ]),
        ),
        "cart.tiers" => c(rt::list_codec(tier_codec()), List::from(vec![Tier::Basic, Tier::Silver, Tier::Gold])),
        "trees.full" => c(trees::tree_codec(), trees::tree_full(&nat(arg(0)), &nat(arg(1)), "n".to_string())),
        "trees.path" => c(trees::tree_codec(), trees::tree_path(&nat(arg(0)))),
        "trees.value" => c(trees::value_codec(), trees::value_sample(&nat(arg(0)))),
        "trees.expr" => c(trees::expr_codec(), trees::expr_chain(&nat(arg(0)))),
        "spike.pair" => c(
            pair_codec(rt::string_codec()),
            swap(Pair { fst: "x".to_string(), snd: "y".to_string() }),
        ),
        "spike.pairNat" => c(pair_codec(rt::nat_codec()), swap(Pair { fst: Nat::from(1), snd: Nat::from(2) })),
        "spike.shapes" => c(
            rt::list_codec(shape_codec()),
            List::from(vec![
                Shape::Circle { r: Nat::from(2) },
                Shape::Rect { w: Nat::from(3), h: Nat::from(4) },
                Shape::Empty,
            ]),
        ),
        "spike.posnat" => c(pos_nat_codec(), pos_nat_one()),
        "regress.odd" => c(rt::list_codec(odd_codec()), odd_sample()),
        "regress.labeled" => {
            c(rt::list_codec(labeled_codec()), List::from(vec![mk_item("t".to_string()), Labeled::Blank]))
        }
        "regress.wide" => c(rt::prod_codec(narrow_codec(), wide_codec()), (narrow(bump_a(wide())), bump_a(wide()))),
        "regress.pt" => c(
            rt::list_codec(regress::pt_codec()),
            List::from(vec![
                regress::Pt { x: Nat::from(0), y: int("-5") },
                regress::Pt { x: Nat::from(7), y: int("123456789012345678901234567890") },
            ]),
        ),
        "regress.widths" => c(rt::prod_codec(rt::uint8_codec(), rt::uint64_codec()), widths(4294967295)),
        "regress.meters" => c(rt::list_codec(regress::meter_codec()), regress::meters(nat(arg(0)))),
        "semantics.pt" => c(semantics::pt_codec(), semantics::Pt { x: int("-1"), y: Nat::from(1) }),
        "semantics.enums" => c(
            rt::prod_codec(suit_codec(), rt::list_codec(color_codec())),
            (Suit::Spades, List::from(vec![Color::Red, Color::Blue])),
        ),
        "lib.split" => c(
            rt::prod_codec(rt::list_codec(order_codec()), rt::list_codec(order_codec())),
            split(List::from(vec![
                Order { id: "o1".to_string(), cents: Nat::from(5), paid: true },
                Order { id: "o\n2".to_string(), cents: Nat::from(0), paid: false },
            ])),
        ),
        "classes.money" => c(
            rt::list_codec(money_codec()),
            List::from(vec![Money { cents: Nat::from(0) }, Money { cents: Nat::from(12345) }]),
        ),
        "classes.order" => c(
            rt::list_codec(ordering_codec()),
            List::from(vec![
                order(&Nat::from(1), &Nat::from(2)),
                order(&Nat::from(2), &Nat::from(2)),
                order(&Nat::from(3), &Nat::from(2)),
            ]),
        ),
        "builtin.strings" => c(
            rt::list_codec(rt::string_codec()),
            strs(&["", "\"quoted\" \\ back", "tab\tnl\ncr\rff\x0cbs\x08nul\0us\x1f del\x7f", "é 𝄞 \u{2028} \u{e000}"]),
        ),
        "builtin.chars" => {
            c(rt::list_codec(rt::char_codec()), List::from(vec!['a', '"', '\0', 'é', '𝄞', '\u{ffff}']))
        }
        "builtin.except" => c(
            rt::list_codec(rt::except_codec(rt::string_codec(), rt::nat_codec())),
            List::from(vec![Ok(Nat::from(3)), Err("bad".to_string())]),
        ),
        "builtin.optionUnit" => c(rt::list_codec(rt::option_codec(rt::unit_codec())), List::from(vec![None, Some(())])),
        "builtin.options" => {
            c(rt::list_codec(rt::option_codec(rt::nat_codec())), List::from(vec![None, Some(Nat::from(0))]))
        }
        "builtin.nestedOptions" => c(
            rt::list_codec(rt::option_codec(rt::option_codec(rt::nat_codec()))),
            List::from(vec![None, Some(None), Some(Some(Nat::from(0)))]),
        ),
        "builtin.optionMap" => c(
            rt::map_codec(rt::string_codec(), rt::option_codec(rt::nat_codec())),
            [("a".to_string(), None), ("b".to_string(), Some(Nat::from(2)))].into_iter().collect::<Map<_, _>>(),
        ),
        "nested.slots" => c(slots_codec(), mk_slots(parse_nested(arg(0)), arg(1) == "t")),
        "generic.holder" => c(holder_at_option_t_codec(rt::nat_codec()), mk_holder(parse_opts(arg(0)))),
        "generic.holderOpts" => c(holder_at_option_t_codec(rt::nat_codec()), holder_of_opts(parse_opts(arg(0)))),
        // JSON keys and tags are Lean's names, not the generated identifiers
        "names.rate" => c(json_names::rate_codec(), json_names::mk_rate(nat(arg(0)))),
        "names.shapes" => c(rt::list_codec(json_names::shape_codec()), json_names::mk_shapes(nat(arg(0)))),
        "names.dir" => c(json_names::dir_codec(), json_names::mk_dir(&nat(arg(0)))),
        "builtin.uints" => c(
            rt::prod_codec(
                rt::uint8_codec(),
                rt::prod_codec(rt::uint16_codec(), rt::prod_codec(rt::uint32_codec(), rt::uint64_codec())),
            ),
            (255, (65535, (4294967295, u64::MAX))),
        ),
        "builtin.ints" => c(rt::list_codec(rt::int_codec()), ints(&["0", "-1", "1", "-18446744073709551617"])),
        "builtin.bigNats" => {
            let k = nat(arg(0));
            c(rt::list_codec(rt::nat_codec()), [Nat::from(7).pow(&k), Nat::from(10).pow(&k) + Nat::from(1)].into_iter().collect())
        }
        "builtin.bigInts" => {
            let k = nat(arg(0));
            let (a, b) = (Nat::from(7).pow(&k), Nat::from(10).pow(&k) + Nat::from(1));
            c(rt::list_codec(rt::int_codec()), [-Int::from(a), -Int::from(b)].into_iter().collect())
        }
        "builtin.map" => c(
            rt::map_codec(rt::prod_codec(rt::string_codec(), rt::nat_codec()), rt::bool_codec()),
            [
                (("b".to_string(), Nat::from(2)), true),
                (("a".to_string(), Nat::from(10)), false),
                (("a".to_string(), Nat::from(9)), true),
            ]
            .into_iter()
            .collect::<Map<_, _>>(),
        ),
        "builtin.set" => c(
            rt::set_codec(rt::string_codec()),
            ["z", "é", "𝄞", "\u{e000}", "a"].iter().map(|x| (x.to_string(), ())).collect::<Map<_, _>>(),
        ),
        "builtin.treeMap" => c(
            rt::tree_map_codec(rt::string_codec(), rt::nat_codec()),
            rt::TreeMap::of_list(
                [("z", Nat::from(1)), ("", Nat::from(2)), ("é", Nat::from(3)), ("😀", Nat::from(4)), ("a", Nat::from(5)), ("a", Nat::from(6))]
                    .into_iter()
                    .map(|(k, v)| (k.to_string(), v))
                    .collect(),
            ),
        ),
        "builtin.treeSet" => c(
            rt::tree_set_codec(rt::int_codec()),
            rt::TreeMap::of_keys(vec![Int::from(3), -Int::from(1), Int::from(2), Int::from(3)].into_iter().collect()),
        ),
        "builtin.unit" => c(rt::unit_codec(), ()),
        _ => return None,
    })
}

#[test]
fn codecs_agree_with_leans_encoding_on_every_vector() {
    let vs = vectors("codecs.json");
    let vs = vs.as_array().unwrap();
    let mut seen = BTreeSet::new();
    for v in vs {
        let kind = s(v, "kind");
        let args: Vec<String> = v["args"].as_array().unwrap().iter().map(|a| a.as_str().unwrap().to_string()).collect();
        let check = case(kind, &args).unwrap_or_else(|| panic!("no Rust case for {kind}"));
        seen.insert(kind.to_string());
        check(s(v, "json"), &format!("{kind} {}", args.join(" ")));
    }
    // the TypeScript test's kinds: every one has vectors
    assert_eq!(seen.len(), 51, "kinds seen: {seen:?}");
}

// Random values: a small seeded generator (the TypeScript test's).
struct Rand(u64);

impl Rand {
    fn next(&mut self, n: u64) -> u64 {
        self.0 = (self.0 * 1103515245 + 12345) % 2147483648;
        self.0 % n
    }
    fn str(&mut self) -> String {
        const CHARS: [&str; 12] = ["a", "Z", "0", "\"", "\\", "\n", "\0", "é", "𝄞", "\u{2028}", "\u{e000}", "\u{ffff}"];
        (0..self.next(5)).map(|_| CHARS[self.next(12) as usize]).collect()
    }
    fn big(&mut self) -> Nat {
        match self.next(6) {
            0 => nat("0"),
            1 => nat("1"),
            2 => nat("18446744073709551615"),
            3 => nat("18446744073709551616"),
            4 => nat("1000000000000000000000000000000"),
            _ => Nat::from(self.next(1000)),
        }
    }
    fn list<T>(&mut self, mut f: impl FnMut(&mut Rand) -> T) -> List<T> {
        let n = self.next(4);
        (0..n).map(|_| f(self)).collect()
    }
}

fn round_trip<T: PartialEq + Debug + 'static>(codec: &Codec<T>, value: &T) {
    let text = codec.encode(value);
    let back = codec.decode(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
    assert_eq!(&back, value, "{text}");
    assert_eq!(codec.encode(&back), text);
}

#[test]
fn random_values_round_trip_and_encode_deterministically() {
    let mut r = Rand(12345);
    let packets = rt::list_codec(paxos::packet_codec());
    let items = rt::list_codec(line_item_codec());
    let pts = rt::list_codec(regress::pt_codec());
    let pairs = pair_codec(rt::option_codec(rt::char_codec()));
    let states = state_codec();
    let maps = rt::map_codec(rt::string_codec(), rt::list_codec(rt::int_codec()));
    let leases = rt::list_codec(lease_codec());
    let ballot = |r: &mut Rand| paxos::Ballot { round: r.big(), node: r.big() };
    for i in 0..2000 {
        match i % 7 {
            0 => round_trip(&packets, &r.list(|r| {
                let msg = match r.next(4) {
                    0 => paxos::Msg::Prepare { b: ballot(r) },
                    1 => {
                        let b = ballot(r);
                        let accepted = if r.next(2) == 1 { None } else { Some((ballot(r), r.str())) };
                        paxos::Msg::Promise { b, accepted }
                    }
                    2 => paxos::Msg::Nack { b: ballot(r), promised: ballot(r) },
                    _ => paxos::Msg::Decided { v: r.str() },
                };
                paxos::Packet { src: r.big(), dst: r.big(), msg }
            })),
            1 => round_trip(&items, &r.list(|r| LineItem { sku: r.str(), unit_cents: r.big(), qty: r.big() })),
            2 => round_trip(&pts, &r.list(|r| {
                let x = r.big();
                let y = Int::from(r.big());
                regress::Pt { x, y: if r.next(2) == 1 { -y } else { y } }
            })),
            3 => {
                let fst = if r.next(2) == 1 { None } else { Some('𝄞') };
                let snd = if r.next(2) == 1 { Some('"') } else { Some('\0') };
                round_trip(&pairs, &Pair { fst, snd })
            }
            4 => {
                let tags: Vec<(String, Tag)> = r.list(|r| (r.str(), Tag { replica: r.big(), counter: r.big() })).iter().cloned().collect();
                let adds = tags.iter().map(|t| (t.clone(), ())).collect();
                let removed = tags.iter().take(1).map(|t| (t.clone(), ())).collect();
                round_trip(&states, &State { adds, removed })
            }
            5 => {
                let m: Map<String, List<Int>> =
                    r.list(|r| (r.str(), r.list(|r| -Int::from(r.big())))).iter().cloned().collect();
                round_trip(&maps, &m)
            }
            _ => round_trip(&leases, &r.list(|r| {
                let big = [0, 1, 1000, rt::MAX53 - 1, rt::MAX53][r.next(5) as usize];
                let from = big as i64;
                Lease { lease_from: if r.next(2) == 1 { -from } else { from }, lease_ms: big }
            })),
        }
    }
}

#[test]
fn nat53_and_int53_are_json_numbers() {
    let l = Lease { lease_from: -(rt::MAX53 as i64), lease_ms: rt::MAX53 };
    assert_eq!(l.to_json(), r#"{"leaseFrom":-9007199254740991,"leaseMs":9007199254740991}"#);
    assert_eq!(Lease::from_json(&l.to_json()), Ok(l));
    // a whole number written with an exponent or a fraction of zero is that number
    assert_eq!(rt::n53_codec().decode("1e3"), Ok(1000));
    assert_eq!(rt::i53_codec().decode("-2.0"), Ok(-2));
    let bad: [(&Codec<u64>, &str, &str); 5] = [
        // numbers are named as JavaScript writes them
        (&rt::n53_codec(), "1e21", "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got the number 1e+21"),
        (&rt::n53_codec(), "0.0000001", "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got the number 1e-7"),
        (&rt::n53_codec(), "-1", "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got the number -1"),
        (&rt::n53_codec(), "9007199254740992", "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got the number 9007199254740992"),
        (&rt::n53_codec(), "\"1\"", "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got the string \"1\""),
    ];
    for (codec, j, message) in bad {
        assert_eq!(codec.decode(j).unwrap_err().to_string(), message, "{j}");
    }
    // whole numbers past 2^53 as JavaScript's `String(number)` writes them
    // (its shortest digits, then zeros), not through `i64` (which saturates
    // past 2^63)
    let n53 = "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got the number ";
    for (j, shown) in [
        ("1e20", "100000000000000000000"),
        ("-1e20", "-100000000000000000000"),
        ("123456789012345678901", "123456789012345680000"),
        ("9.3e18", "9300000000000000000"),
        ("9223372036854775808", "9223372036854776000"),
        ("1152921504606846976", "1152921504606847000"),
        ("-1.0", "-1"),
    ] {
        assert_eq!(rt::n53_codec().decode(j).unwrap_err().to_string(), format!("{n53}{shown}"), "{j}");
    }
    // JavaScript writes `-0` as `0`
    let e = rt::string_codec().decode("-0").unwrap_err().to_string();
    assert!(e.ends_with("got the number 0"), "{e}");
    assert_eq!(
        Lease::from_json(r#"{"leaseFrom":1.5,"leaseMs":0}"#).unwrap_err().to_string(),
        "$.leaseFrom: expected an Int53 (a whole number of magnitude below 2^53), got the number 1.5"
    );
}

#[test]
fn structures_with_map_fields_round_trip() {
    // Raft nodes hold `next_index`/`match_index : HashMap Nat Nat`
    let c = raft::simulate(&raft_cfg(1), 99, Nat::from(400));
    let codec = raft::cluster_codec();
    let text = codec.encode(&c);
    assert!(text.contains(r#""nextIndex":[["#), "{text}");
    assert_eq!(codec.decode(&text).as_ref(), Ok(&c));
    // a duplicate key in a map field is rejected at the field's path
    let n = raft::node_codec();
    let node = raft::node_init(Nat::from(1), nats(&[0, 2]));
    let dup = n.encode(&node).replace(r#""nextIndex":[]"#, r#""nextIndex":[["0","1"],["0","2"]]"#);
    assert_eq!(n.decode(&dup).unwrap_err().to_string(), "$.nextIndex: duplicate key in a map");
}

#[test]
fn maps_and_sets_encode_the_same_whatever_their_insertion_order() {
    let m = rt::map_codec(rt::string_codec(), rt::nat_codec());
    let a: Map<String, Nat> = [("x", 1), ("𝄞", 2), ("\u{e000}", 3)].iter().map(|(k, v)| (k.to_string(), Nat::from(*v))).collect();
    let b: Map<String, Nat> = [("\u{e000}", 3), ("x", 1), ("𝄞", 2)].iter().map(|(k, v)| (k.to_string(), Nat::from(*v))).collect();
    assert_eq!(m.encode(&a), m.encode(&b));
    assert_eq!(m.encode(&a), "[[\"x\",\"1\"],[\"\u{e000}\",\"3\"],[\"𝄞\",\"2\"]]");
}

#[test]
fn to_json_and_from_json_for_types_without_parameters() {
    let item = LineItem { sku: "a".to_string(), unit_cents: Nat::from(1), qty: Nat::from(2) };
    assert_eq!(item.to_json(), r#"{"sku":"a","unitCents":"1","qty":"2"}"#);
    assert_eq!(LineItem::from_json(r#"{"sku":"a","unitCents":"1","qty":"2","extra":1}"#), Ok(item));
    assert_eq!(Tier::Gold.to_json(), r#""gold""#);
    // a field named `tag` is `tag_` (the discriminant is `tag`)
    let item = mk_item("t".to_string());
    assert!(item.to_json().starts_with(r#"{"tag":"item","tag_":"t","#), "{}", item.to_json());
    assert_eq!(Labeled::from_json(&item.to_json()), Ok(item));
}

fn err<T: Debug + 'static>(codec: Codec<T>, j: &str) -> String {
    let e: DecodeError = codec.decode(j).expect_err(j);
    e.to_string()
}

#[test]
fn long_numbers_and_strings_decode_in_subquadratic_time() {
    // 200,000 digits (num-bigint's parse is quadratic) and characters (the
    // string scan was quadratic)
    let nines = "9".repeat(200_000);
    assert_eq!(rt::nat_codec().decode(&format!("\"{nines}\"")).unwrap().to_string(), nines);
    let ten = format!("-1{}", "0".repeat(200_000));
    assert_eq!(rt::int_codec().decode(&format!("\"{ten}\"")).unwrap().to_string(), ten);
    let s = "é𝄞".repeat(100_000);
    assert_eq!(rt::string_codec().decode(&format!("\"{s}\"")).unwrap(), s);
}

#[test]
fn decoders_reject_malformed_input_with_the_json_path() {
    let bad: Vec<(String, &str)> = vec![
        (err(line_item_codec(), r#"{"sku":"a","unitCents":1,"qty":"2"}"#), "$.unitCents: expected a Nat as a string of decimal digits, got the number 1"),
        (err(line_item_codec(), r#"{"sku":"a","qty":"2"}"#), r#"$: missing field "unitCents""#),
        (err(line_item_codec(), "[]"), "$: expected a LineItem (an object), got an array"),
        (err(rt::list_codec(line_item_codec()), r#"[{"sku":"a","unitCents":"1","qty":"-2"}]"#), r#"$[0].qty: expected a Nat as a string of decimal digits, got the string "-2""#),
        (err(rt::nat_codec(), r#""007""#), r#"$: expected a Nat as a string of decimal digits, got the string "007""#),
        (err(rt::int_codec(), r#""-0""#), r#"$: expected an Int as a string of decimal digits, got the string "-0""#),
        (err(rt::uint8_codec(), r#""256""#), "$: 256 is out of range for UInt8"),
        (err(shape_codec(), r#"{"tag":"square"}"#), r#"$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got the string "square""#),
        (err(shape_codec(), r#"{"tag":"rect","w":"1"}"#), r#"$: missing field "h""#),
        (err(tier_codec(), r#""platinum""#), r#"$: expected a constructor of Tier ("basic", "silver", "gold"), got the string "platinum""#),
        (err(rt::char_codec(), r#""ab""#), r#"$: expected a Char (a string of one code point), got the string "ab""#),
        (err(rt::char_codec(), r#""\uD800""#), r#"$: expected a Char (a string of one code point), got the string "\ud800""#),
        (err(rt::string_codec(), r#""x\uDC00""#), "$: a string with a lone surrogate is not a Lean String"),
        (err(rt::prod_codec(rt::nat_codec(), rt::nat_codec()), r#"["1"]"#), "$: expected a pair (an array of 2 elements), got an array"),
        (err(rt::set_codec(rt::nat_codec()), r#"["1","1"]"#), "$: duplicate element in a set"),
        (err(rt::map_codec(rt::nat_codec(), rt::bool_codec()), r#"[["1",true],["2"]]"#), "$[1]: expected a [key, value] pair, got an array"),
        (err(rt::except_codec(rt::string_codec(), rt::nat_codec()), r#"{"okay":"1"}"#), r#"$: expected an object {"ok": ...} or {"error": ...}, got an object"#),
        (err(rt::option_codec(rt::unit_codec()), "{}"), r#"$: missing field "some""#),
        (err(paxos::packet_codec(), r#"{"src":"0","dst":"1","msg":{"tag":"promise","b":{"round":"1","node":"x"},"accepted":null}}"#), r#"$.msg.b.node: expected a Nat as a string of decimal digits, got the string "x""#),
        // beyond the TypeScript list: keys that are not identifiers, long strings, bad JSON
        (err(rt::map_codec(rt::string_codec(), rt::nat_codec()), r#"[["a",true]]"#), "$[0][1]: expected a Nat as a string of decimal digits, got the boolean true"),
        (err(rt::unit_codec(), "nul"), "$: not JSON: unexpected character at byte 0"),
    ];
    for (got, want) in &bad {
        assert_eq!(got, want);
    }
    // a string's description is cut at 40 UTF-16 units; it is not a string error
    assert_eq!(
        err(rt::nat_codec(), &format!("\"{}\"", "x".repeat(50))),
        format!("$: expected a Nat as a string of decimal digits, got the string \"{}…\"", "x".repeat(40))
    );
}

#[test]
fn decode_errors_are_std_errors() {
    fn takes(_: &dyn std::error::Error) {}
    let e = Money::from_json("{}").unwrap_err();
    takes(&e);
    assert_eq!((e.path.as_str(), e.message.as_str()), ("$", r#"missing field "cents""#));
}
