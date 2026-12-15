//! Values deeper than the host's stack (audit/rs R3, R19): dropping, `==`,
//! `Ord`, `Hash`, `Debug`, `to_json` and `from_json` of a 1,000,000-link
//! chain run on a thread with a small stack, where recursion over the value
//! would overflow it (an abort, not a panic). Expected values are Lean's
//! (tests/vectors/deepvalues.json and deepcodecs.json).

use std::collections::HashSet;

use fixtures::fixtures::deep_values::{Nest, Ping, Pong, nest_build, nest_build_off, nest_length, ping_build};
use fixtures::fixtures::trees::{Chain, Tree, chain_codec, tree_codec};
use fixtures::rt::{self, Nat, Rec};
use leanto_rs_tests::vectors;
use serde_json::Value;

/// Runs `f` on a thread with a 1 MiB stack (a main thread has 8, a test
/// thread 2): a recursion per level would overflow it long before a million.
fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(1 << 20).spawn(f).unwrap().join().unwrap();
}

fn fnv1a(s: &str) -> u64 {
    s.bytes().fold(2166136261u32, |h, b| (h ^ b as u32).wrapping_mul(16777619)) as u64
}

/// `text` has the length and hash Lean's text has.
fn same_text(what: &str, text: &str, v: &Value) {
    assert_eq!(text.len() as u64, v["bytes"].as_u64().unwrap(), "{what}: length");
    assert_eq!(fnv1a(text), v["fnv1a"].as_u64().unwrap(), "{what}: FNV-1a");
}

fn n_of(v: &Value, k: &str) -> u64 {
    v[k].as_u64().unwrap()
}

#[test]
fn a_million_links_compare_hash_and_drop() {
    on_small_stack(|| {
        let v = vectors("deepvalues.json");
        let n = n_of(&v, "n");
        let w = &v["nest"];
        let a = nest_build(&Nat::from(n));
        let b = nest_build(&Nat::from(n));
        let c = nest_build_off(&Nat::from(n));
        assert_eq!(nest_length(a.clone()), Nat::from(n_of(w, "length")));
        assert_eq!(a == b, w["eqSame"].as_bool().unwrap());
        assert_eq!(a == c, w["eqOff"].as_bool().unwrap());
        let ord = |o: std::cmp::Ordering| match o {
            std::cmp::Ordering::Less => "lt",
            std::cmp::Ordering::Equal => "eq",
            std::cmp::Ordering::Greater => "gt",
        };
        assert_eq!(ord(a.cmp(&b)), w["cmpSame"]);
        assert_eq!(ord(a.cmp(&c)), w["cmpOff"]);
        assert_eq!(ord(c.cmp(&a)), w["cmpOffRev"]);
        assert_eq!(a.partial_cmp(&c).map(ord), w["cmpOff"].as_str());
        // equal values hash equally: as many as Lean's `==` tells apart
        let set: HashSet<Nest> = [a.clone(), b.clone(), c.clone()].into_iter().collect();
        assert_eq!(set.len(), if a == b { 2 } else { 3 });
        // a shared tail is dropped once, by its last owner
        let shared = Nest::More { n: Nat::from(0u64), rest: Rec::new(a.clone()) };
        drop(a);
        drop(shared);
        drop(set);
        drop((b, c));
    });
}

#[test]
fn a_million_links_print() {
    on_small_stack(|| {
        let n = 1_000_000;
        let a = nest_build(&Nat::from(n as u64));
        // what `#[derive(Debug)]` prints, built here
        let mut want = String::new();
        for i in 1..=n {
            want.push_str("More { n: ");
            want.push_str(&i.to_string());
            want.push_str(", rest: ");
        }
        want.push_str("Stop");
        for _ in 0..n {
            want.push_str(" }");
        }
        assert!(format!("{a:?}") == want, "Debug of a deep Nest");
    });
}

/// A copy of `Nest` with the derived `Debug`, to compare `{:#?}` with.
#[derive(Debug)]
#[allow(dead_code)] // read by `Debug` only
enum Mirror {
    Stop,
    More { n: Nat, rest: Box<Mirror> },
}

#[test]
fn pretty_debug_is_derive_s_past_the_segment() {
    // deeper than `rt::DEEP_SEGMENT`, shallow enough for `Mirror`'s
    // recursion; inside lists, options and other values too
    let n = 3 * rt::DEEP_SEGMENT as u64 + 5;
    let a = nest_build(&Nat::from(n));
    let mut m = Mirror::Stop;
    for i in (1..=n).rev() {
        m = Mirror::More { n: Nat::from(i), rest: Box::new(m) };
    }
    assert_eq!(format!("{a:#?}"), format!("{m:#?}"));
    assert_eq!(format!("{a:?}"), format!("{m:?}"));
    let xs = rt::List::from([a.clone(), nest_build(&Nat::from(2u64))]);
    let ms = vec![m, Mirror::More { n: Nat::from(1u64), rest: Box::new(Mirror::More { n: Nat::from(2u64), rest: Box::new(Mirror::Stop) }) }];
    assert_eq!(format!("{:#?}", (Some(&xs), 7)), format!("{:#?}", (Some(&ms), 7)));
    assert_eq!(format!("{:?}", (Some(&xs), 7)), format!("{:?}", (Some(&ms), 7)));
}

#[test]
fn deep_json_round_trips() {
    on_small_stack(|| {
        let v = vectors("deepvalues.json");
        let (n, m) = (n_of(&v, "n"), n_of(&v, "m"));
        let small = nest_build(&Nat::from(3u64));
        assert_eq!(small.to_json(), v["nest"]["small"].as_str().unwrap());
        let a = nest_build(&Nat::from(m));
        let text = a.to_json();
        same_text("Nest", &text, &v["nest"]["json"]);
        assert_eq!(Nest::from_json(&text).as_ref(), Ok(&a));
        // a million: what `to_json` writes, `from_json` reads back
        let a = nest_build(&Nat::from(n));
        let text = a.to_json();
        let back = Nest::from_json(&text).unwrap();
        assert!(back == a);
        // mutual types
        let p = ping_build(&Nat::from(m));
        assert_eq!(p == ping_build(&Nat::from(m)), v["ping"]["eqSame"].as_bool().unwrap());
        assert_eq!(p == ping_build(&Nat::from(m - 1)), v["ping"]["eqShorter"].as_bool().unwrap());
        let text = p.to_json();
        same_text("Ping", &text, &v["ping"]["json"]);
        assert!(Ping::from_json(&text).unwrap() == p);
        let _ = Pong::Pong { next: Rec::new(p) };
    });
}

#[test]
fn trees_and_chains_nested_through_lists_and_options() {
    on_small_stack(|| {
        let v = vectors("deepcodecs.json");
        for case in v.as_array().unwrap() {
            let n: u64 = case["args"][0].as_str().unwrap().parse().unwrap();
            match case["kind"].as_str().unwrap() {
                "trees.path" => {
                    let t: Tree = tree_path(n);
                    let text = tree_codec().encode(&t);
                    check_text(&text, case);
                    assert!(tree_codec().decode(&text).unwrap() == t);
                    assert_eq!(format!("{t:?}").len(), format!("{:?}", t.clone()).len());
                }
                "trees.chain" => {
                    let c: Chain = chain_down(n);
                    let text = chain_codec().encode(&c);
                    check_text(&text, case);
                    assert!(chain_codec().decode(&text).unwrap() == c);
                }
                k => panic!("{k}"),
            }
        }
    });
}

/// Lean's `Tree.path n` (Fixtures/Trees.lean), built by a loop: the generated
/// `tree_path` recurses once per level, past this stack at 100,000, and Rust
/// cannot recover from that (docs/limitations.md, "Recursion depth"). The
/// codecs are what is tested; Lean's JSON (or its hash) checks the value.
fn tree_path(n: u64) -> Tree {
    let mut t = Tree::Node { label: String::from("end"), children: rt::List::new() };
    for i in 0..n {
        t = Tree::Node { label: i.to_string(), children: rt::List::cons(t, rt::List::new()) };
    }
    t
}

/// Lean's `Chain.down n`, built by a loop (as `tree_path`).
fn chain_down(n: u64) -> Chain {
    let mut c = Chain::Link { n: Nat::from(0u64), next: Rec::new(None) };
    for i in 1..=n {
        c = Chain::Link { n: Nat::from(i), next: Rec::new(Some(c)) };
    }
    c
}

fn check_text(text: &str, case: &Value) {
    match case.get("json") {
        Some(j) => assert_eq!(text, j.as_str().unwrap()),
        None => same_text(case["kind"].as_str().unwrap(), text, case),
    }
}

#[test]
fn deep_json_input_is_a_value_or_an_error() {
    on_small_stack(|| {
        let n = 1_000_000;
        for text in [
            format!("{}{}", "[".repeat(n), "]".repeat(n)),
            "{\"a\":".repeat(n) + "1" + &"}".repeat(n),
            "[".repeat(n),
        ] {
            // `$` or `$.tag`: a located error, not a crash
            let e = Nest::from_json(&text).unwrap_err();
            assert!(e.path.starts_with('$'), "{e}");
        }
        let at = format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert!(rt::parse_json(&at).is_ok());
    });
}
