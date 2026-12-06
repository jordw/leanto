"""The fuzz harness's per-case watchdog (tests/fuzz/fuzz.py, run_driver): a
driver that stops producing results is killed, its case is reported as a
hang, and the driver starts again on the cases after it. Run by lane fuzz
before the fuzzing itself; needs only Python (no generated code).

    python tests/fuzz/watchdog_test.py
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fuzz  # noqa: E402

# A driver like the real ones (one flushed JSON line per case, in order)
# that sleeps forever on any case whose input is "hang", and whose child
# process would outlive it if only the driver were killed.
DRIVER = r'''
import json, subprocess, sys, time
subprocess.Popen([sys.executable, "-c", "import time; time.sleep(3600)"])
for line in open(sys.argv[1], encoding="utf-8"):
    c = json.loads(line)
    if c["input"] == "hang":
        time.sleep(3600)
    print(json.dumps({"id": c["id"], "kind": "ok", "text": c["input"]}), flush=True)
'''


def main() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "driver.py").write_text(DRIVER, encoding="utf-8")
        cases = [{"id": f"t:0:{i}", "probe": "p", "input": inp}
                 for i, inp in enumerate(["a", "b", "hang", "c", "hang", "d"])]
        t0 = time.time()
        res = fuzz.run_driver([sys.executable, str(work / "driver.py")], cases, work, "test",
                              case_timeout=1.0, seed=7)
        took = time.time() - t0
    kinds = {i: r["kind"] for i, r in res.items()}
    want = {"t:0:0": "ok", "t:0:1": "ok", "t:0:2": "hang", "t:0:3": "ok", "t:0:4": "hang", "t:0:5": "ok"}
    ok = kinds == want and took < 20
    case = {"id": "t:0:2", "probe": "p", "expect": "lenient", "out": ""}
    ok = ok and fuzz.verdict(case, res["t:0:2"]) == "hang"
    print(f"watchdog: {kinds} in {took:.1f} s: {'ok' if ok else 'FAILED (want ' + str(want) + ')'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
