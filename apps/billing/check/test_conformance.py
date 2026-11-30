"""Conformance: every seeded simulation in vectors/billing.json, computed by
Lean, must come out the same from the generated Python."""
import json
import pathlib
import sys

# the generated package (run.sh writes it to .lake/conf/pygen)
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / ".lake" / "conf"))

from pygen.billing.sim import run_summary, simulate  # noqa: E402  # pyright: ignore[reportMissingImports, reportUnknownVariableType]

VECTORS = json.loads((pathlib.Path(__file__).parent.parent / "vectors" / "billing.json").read_text())


def test_simulated_runs_match_lean() -> None:
    for v in VECTORS:
        got = run_summary(simulate(int(v["seed"]), int(v["failPct"]), int(v["steps"])))
        assert got == v["summary"], f"seed {v['seed']}, {v['steps']} steps"
