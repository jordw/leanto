//! Arrays held in HashMap values (Fixtures/MapValues.lean): host code steps
//! a map of rooms one event at a time and keeps what each call hands out (a
//! room's old log, the old map); every value must stay as Lean says while
//! later calls run (tests/vectors/MapValues.lean). Rust passes values: a
//! clone kept by the host shares its arrays until one side changes them.

use fixtures::fixtures::map_values::{
    Room, book_keep, book_peek, dump, dump_map, init, mk_ev, run, step,
};
use fixtures::rt::{List, Map, Nat};
use leanto_rs_tests::{nat, vectors};
use serde_json::{Value, json};

fn dump_j(d: List<(Nat, List<Nat>)>) -> Value {
    Value::Array(
        d.iter()
            .map(|(k, xs)| json!([k.to_string(), xs.iter().map(|x| x.to_string()).collect::<Vec<_>>()]))
            .collect(),
    )
}

#[test]
fn rooms_in_a_map_stepped_from_host_code_are_leans() {
    let cases = vectors("mapvalues.json");
    for c in cases.as_array().expect("an array") {
        let at = c["events"].to_string();
        let events: Vec<Vec<Nat>> = c["events"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| e.as_array().unwrap().iter().map(|x| nat(x.as_str().unwrap())).collect())
            .collect();
        let evs: List<_> = events
            .iter()
            .map(|e| mk_ev(e[0].clone(), e[1].clone(), e[2].clone(), e[3].clone()))
            .collect();
        let mut s = init();
        for e in evs.iter() {
            s = step(s, e.clone());
        }
        assert_eq!(s.n.to_string(), c["n"].as_str().unwrap(), "{at}");
        assert_eq!(dump_j(dump(s)), c["rooms"], "{at}");
        assert_eq!(dump_j(dump(run(init(), evs))), c["rooms"], "{at}");
        let (mut p, mut q) = (init(), init());
        let mut peeks: Vec<List<Nat>> = vec![];
        let mut keeps: Vec<Map<Nat, Room>> = vec![];
        for e in events.iter().filter(|e| e[0] == Nat::from(0u64)) {
            let (p2, l) = book_peek(p, e[1].clone(), e[3].clone());
            p = p2;
            peeks.push(l);
            let (q2, m) = book_keep(q, e[1].clone(), e[3].clone());
            q = q2;
            keeps.push(m);
        }
        assert_eq!(dump_j(dump(p)), c["peek"], "{at}");
        let peeks_j: Vec<Value> = peeks
            .iter()
            .map(|l| json!(l.iter().map(|x| x.to_string()).collect::<Vec<_>>()))
            .collect();
        assert_eq!(Value::Array(peeks_j), c["peeks"], "{at}");
        assert_eq!(dump_j(dump(q)), c["keep"], "{at}");
        let keeps_j: Vec<Value> = keeps.into_iter().map(|m| dump_j(dump_map(m))).collect();
        assert_eq!(Value::Array(keeps_j), c["keeps"], "{at}");
    }
}
