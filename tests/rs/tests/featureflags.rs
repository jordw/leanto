//! Feature-flag rollouts (Examples/FeatureFlags.lean; port of
//! tests/ts/featureflags.test.ts): every user must land in the same bucket as
//! in Lean (tests/vectors/featureflags.json), whatever the ids contain.

use fixtures::examples::feature_flags::{bucket, fnv1a, in_rollout};
use leanto_rs_tests::{nat, s, vectors};
use serde_json::json;

#[test]
fn generated_rollouts_reproduce_every_lean_bucket() {
    let v = vectors("featureflags.json");
    let percents: Vec<&str> = v["percents"].as_array().unwrap().iter().map(|p| p.as_str().unwrap()).collect();
    let cases = v["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1326);
    for c in cases {
        let (flag, user) = (s(c, "flag"), s(c, "userId"));
        let actual = json!({
            "hash": fnv1a(format!("{flag}:{user}").bytes().collect()).to_string(),
            "bucket": bucket(flag.into(), user.into()).to_string(),
            "inRollout": percents.iter().map(|p| in_rollout(flag.into(), user.into(), nat(p))).collect::<Vec<_>>(),
        });
        let expected = json!({ "hash": c["hash"], "bucket": c["bucket"], "inRollout": c["inRollout"] });
        assert_eq!(actual, expected, "{flag:?} {user:?}");
    }
}
