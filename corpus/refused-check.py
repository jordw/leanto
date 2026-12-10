#!/usr/bin/env python3
"""Check one refused hard-corpus module's build log against its metadata.

Usage: refused-check.py <module> <build-log>

bin/corpus --set hard builds every module that corpus/hard/manifest.json
marks refused (the build must fail: the @[leanto] refusals are errors) and
runs this check on the captured output. Every reason substring recorded
for the module in the manifest (`refusedReasons`, from programs.json) must
appear in the log: a module that starts translating is caught by the
build succeeding, and one refused for a different reason is caught here.
Exits 1, naming the module and the missing reasons, otherwise.
"""
import json
import pathlib
import sys


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: refused-check.py <module> <build-log>", file=sys.stderr)
        return 2
    module, log_path = sys.argv[1], pathlib.Path(sys.argv[2])
    root = pathlib.Path(__file__).resolve().parent.parent
    manifest = json.loads((root / "corpus/hard/manifest.json").read_text())
    reasons = sorted({tuple(e["refusedReasons"]) for e in manifest
                      if e.get("refused") and e.get("module") == module})
    if not reasons:
        print(f"refused-check: {module}: not a refused module in "
              "corpus/hard/manifest.json (no refusedReasons)", file=sys.stderr)
        return 1
    if len(reasons) != 1:
        print(f"refused-check: {module}: manifest entries disagree on its "
              "refusedReasons", file=sys.stderr)
        return 1
    log = log_path.read_text(errors="replace")
    missing = [r for r in reasons[0] if r not in log]
    if missing:
        print(f"refused-check: {module}: build failed without these expected "
              "refusal reasons:", file=sys.stderr)
        for r in missing:
            print(f"  {r}", file=sys.stderr)
        print("build log (tail):", file=sys.stderr)
        print("\n".join(log.splitlines()[-30:]), file=sys.stderr)
        return 1
    print(f"refused-check: {module}: refused as recorded "
          f"({len(reasons[0])} reason(s))")
    return 0


if __name__ == "__main__":
    sys.exit(main())
