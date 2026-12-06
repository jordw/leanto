//! Single-decree Paxos (Examples/Paxos.lean; port of tests/ts/paxos.test.ts):
//! the protocol and its simulated cluster are generated from Lean. Every run
//! must match Lean's own run of the same seed exactly (tests/vectors/paxos.json,
//! from tests/vectors/Paxos.lean).

use fixtures::examples::paxos::{Config, cluster_agrees, cluster_chosen, simulate};
use fixtures::rt::Nat;
use leanto_rs_tests::{nat, s, vectors};
use serde_json::{Value, json};

#[test]
fn generated_paxos_reproduces_every_lean_run_exactly() {
    let runs = vectors("paxos.json");
    let runs = runs.as_array().unwrap();
    assert_eq!(runs.len(), 240);
    for r in runs {
        let cfg = Config {
            size: nat(s(r, "size")),
            drop_pct: nat(s(r, "dropPct")),
            timeout_pct: nat(s(r, "timeoutPct")),
        };
        let seed: u64 = s(r, "seed").parse().unwrap();
        let c = simulate(&cfg, seed, nat(s(r, "steps")));
        let actual = json!({
            "chosen": cluster_chosen(c.clone()).iter().collect::<Vec<_>>(),
            "agrees": cluster_agrees(c.clone()),
            "delivered": c.delivered.to_string(),
            "dropped": c.dropped.to_string(),
            "inflight": c.inflight.len().to_string(),
            "finalSeed": c.seed.to_string(),
            "ballots": c.nodes.iter().map(|n| n.ballot.round.to_string()).collect::<Vec<_>>(),
        });
        let expected: Value = actual
            .as_object()
            .unwrap()
            .keys()
            .map(|k| (k.clone(), r[k].clone()))
            .collect::<serde_json::Map<_, _>>()
            .into();
        assert_eq!(
            actual,
            expected,
            "size {} seed {} steps {}",
            s(r, "size"),
            s(r, "seed"),
            s(r, "steps")
        );
    }
}

#[test]
fn agreement_holds_on_many_more_seeds_than_the_vectors_cover() {
    for seed in 0..500u64 {
        let cfg = Config {
            size: Nat::from(5),
            drop_pct: Nat::from(20),
            timeout_pct: Nat::from(5),
        };
        let c = simulate(&cfg, seed, Nat::from(600));
        assert!(
            cluster_agrees(c.clone()),
            "seed {seed}: {:?}",
            cluster_chosen(c)
        );
    }
}
