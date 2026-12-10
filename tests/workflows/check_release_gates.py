#!/usr/bin/env python3
"""release.yml: a manual run must not publish.

workflow_dispatch on a tag ref must only build tarballs (the workflow header
promises as much), so every job that publishes or releases (publish, npm,
pypi, rubygems, crates) must be gated on `github.event_name == 'push'` as well as the tag ref;
pypi, rubygems and crates keep their *_TRUSTED_PUBLISHING variable gates. Exit 1 naming each
job whose gate is missing a condition.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PATH = ROOT / ".github/workflows/release.yml"
JOBS = {
    "publish": [],
    "npm": [],
    "pypi": ["vars.PYPI_TRUSTED_PUBLISHING"],
    "rubygems": ["vars.RUBYGEMS_TRUSTED_PUBLISHING"],
    "crates": ["vars.CRATES_TRUSTED_PUBLISHING"],
}


def job_ifs(text):
    ifs, current = {}, None
    in_jobs = False
    for line in text.splitlines():
        if re.match(r"^jobs:\s*$", line):
            in_jobs = True
            continue
        if in_jobs:
            m = re.match(r"^  ([\w-]+):\s*$", line)
            if m:
                current = m.group(1)
                ifs.setdefault(current, [])
                continue
            if current:
                m = re.match(r"^\s+if:\s*(.+?)\s*$", line)
                if m:
                    ifs[current].append(m.group(1))
    return ifs


def main():
    ifs = job_ifs(PATH.read_text())
    bad = []
    for job, extra in JOBS.items():
        gates = ifs.get(job, [])
        want = ["github.event_name == 'push'", "github.ref_type == 'tag'", *extra]
        if not gates:
            bad.append(f"{job}: no `if:` gate")
            continue
        for w in want:
            if not any(w in g for g in gates):
                bad.append(f"{job}: gate {gates} is missing `{w}`")
    if bad:
        print("release.yml publishing gates:", file=sys.stderr)
        for b in bad:
            print(f"  {b}", file=sys.stderr)
        return 1
    print("release gates: publish, npm, pypi, rubygems and crates all require a push of a tag")
    return 0


if __name__ == "__main__":
    sys.exit(main())
