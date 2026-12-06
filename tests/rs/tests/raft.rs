//! Raft (Examples/Raft.lean; port of tests/ts/raft.test.ts): the protocol and
//! its simulated cluster are generated from Lean. Every run must match Lean's
//! own run of the same seed exactly (tests/vectors/raft.json, from
//! tests/vectors/Raft.lean).

use fixtures::examples::raft::{
    Cluster, Config, cluster_election_safety, cluster_leader_completeness, cluster_leaders,
    cluster_log_matching, cluster_state_machine_safety, node_committed, simulate,
};
use fixtures::rt::Nat;
use leanto_rs_tests::{nat, s, vectors};
use serde_json::{Value, json};

const INPUTS: [&str; 10] = [
    "size",
    "timeoutPct",
    "heartbeatPct",
    "clientPct",
    "crashPct",
    "partitionPct",
    "dropPct",
    "dupPct",
    "seed",
    "steps",
];

fn config_of(r: &Value) -> Config {
    Config {
        size: nat(s(r, "size")),
        timeout_pct: nat(s(r, "timeoutPct")),
        heartbeat_pct: nat(s(r, "heartbeatPct")),
        client_pct: nat(s(r, "clientPct")),
        crash_pct: nat(s(r, "crashPct")),
        partition_pct: nat(s(r, "partitionPct")),
        drop_pct: nat(s(r, "dropPct")),
        dup_pct: nat(s(r, "dupPct")),
    }
}

fn summary(c: &Cluster) -> Value {
    json!({
        "leaders": cluster_leaders(c.clone()).iter().map(|(t, l)| [t.to_string(), l.to_string()]).collect::<Vec<_>>(),
        "terms": c.nodes.iter().map(|n| n.current_term.to_string()).collect::<Vec<_>>(),
        "committed": c.nodes.iter().map(|n| node_committed(n.clone()).iter().map(|e| format!("{}:{}", e.term, e.cmd)).collect::<Vec<_>>()).collect::<Vec<_>>(),
        "logSizes": c.nodes.iter().map(|n| n.log.len().to_string()).collect::<Vec<_>>(),
        "delivered": c.delivered.to_string(),
        "dropped": c.dropped.to_string(),
        "duplicated": c.duplicated.to_string(),
        "crashes": c.crashes.to_string(),
        "partitions": c.partitions.to_string(),
        "requests": c.requests.to_string(),
        "inflight": c.inflight.len().to_string(),
        "finalSeed": c.seed.to_string(),
        "electionSafety": cluster_election_safety(c.clone()),
        "logMatching": cluster_log_matching(c.clone()),
        "stateMachineSafety": cluster_state_machine_safety(c.clone()),
        "leaderCompleteness": cluster_leader_completeness(c.clone()),
    })
}

#[test]
fn generated_raft_reproduces_every_lean_run_exactly() {
    let runs = vectors("raft.json");
    let runs = runs.as_array().unwrap();
    assert_eq!(runs.len(), 180);
    for r in runs {
        let seed: u64 = s(r, "seed").parse().unwrap();
        let c = simulate(&config_of(r), seed, nat(s(r, "steps")));
        let mut expected = r.as_object().unwrap().clone();
        for k in INPUTS {
            expected.remove(k);
        }
        assert_eq!(
            summary(&c),
            Value::Object(expected),
            "size {} seed {} steps {}",
            s(r, "size"),
            s(r, "seed"),
            s(r, "steps")
        );
    }
}

#[test]
fn runs_elect_leaders_commit_entries_and_stay_safe_on_more_seeds() {
    let mut committed = 0;
    for seed in 0..200u64 {
        let cfg = Config {
            size: Nat::from(5),
            timeout_pct: Nat::from(3),
            heartbeat_pct: Nat::from(8),
            client_pct: Nat::from(5),
            crash_pct: Nat::from(1),
            partition_pct: Nat::from(1),
            drop_pct: Nat::from(10),
            dup_pct: Nat::from(5),
        };
        let c = simulate(&cfg, seed, Nat::from(800));
        let sm = summary(&c);
        for k in [
            "electionSafety",
            "logMatching",
            "stateMachineSafety",
            "leaderCompleteness",
        ] {
            assert_eq!(sm[k], json!(true), "seed {seed}: {k}");
        }
        assert!(
            !sm["leaders"].as_array().unwrap().is_empty(),
            "seed {seed}: no leader"
        );
        if !c.committed.is_empty() {
            committed += 1;
        }
    }
    assert!(
        committed >= 190,
        "only {committed} of 200 runs committed entries"
    );
}
