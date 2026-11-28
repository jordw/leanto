"""Feature-flag rollouts (Examples/FeatureFlags.lean; port of
tests/ts/featureflags.test.ts): every user must land in the same bucket as in
Lean (tests/vectors/featureflags.json), whatever the ids contain."""

import json
from pathlib import Path
from typing import Any

from gen.examples import feature_flags as F

V: dict[str, Any] = json.loads((Path(__file__).parent / "../vectors/featureflags.json").read_text())


def test_generated_rollouts_reproduce_every_lean_bucket() -> None:
    percents = [int(p) for p in V["percents"]]
    cases: list[dict[str, Any]] = V["cases"]
    assert len(cases) == 1326
    for c in cases:
        actual: dict[str, Any] = {
            "hash": str(F.fnv1a(tuple(f"{c['flag']}:{c['userId']}".encode()))),
            "bucket": str(F.bucket(c["flag"], c["userId"])),
            "inRollout": [F.in_rollout(c["flag"], c["userId"], p) for p in percents],
        }
        assert actual == {k: c[k] for k in actual}, f"{c['flag']!r} {c['userId']!r}"
