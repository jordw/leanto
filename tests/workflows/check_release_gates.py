#!/usr/bin/env python3
"""release.yml: a manual run must not publish, and crates publishes bytes.

workflow_dispatch on a tag ref must only build tarballs (the workflow header
promises as much), so every job that publishes or releases (publish, npm,
pypi, rubygems, crates) must be gated on `github.event_name == 'push'` as well as the tag ref;
pypi, rubygems and crates keep their *_TRUSTED_PUBLISHING variable gates.

The crates job also has a shape, not just a gate: it must publish the
release's exact .crate bytes through bin/crates-upload (bound to the
released SHA256SUMS, --dry-run validated first, token from
crates-io-auth-action) - never `cargo publish` on an unpacked folder,
which re-packs the crate into different bytes (bin/crates-upload's
docstring; proposals/crates-package.md). Exit 1 naming each violation.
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
# what the crates job must (and must not) contain, as (needle, want, why)
CRATES_SHAPE = [
    ("bin/crates-upload", True, "uploads the exact packed .crate bytes"),
    ("--sha256sums", True, "binds the upload to the released SHA256SUMS"),
    ("--dry-run", True, "validates the body before any upload"),
    ("gh release download", True, "fetches the released SHA256SUMS"),
    ("SHA256SUMS", True, "checks the .crate against the released sums"),
    ("rust-lang/crates-io-auth-action", True, "mints the short-lived Trusted Publishing token"),
    ("steps.auth.outputs.token", True, "passes that token to the upload"),
    ("cargo publish", False, "re-packs an unpacked .crate into different bytes"),
    ("CARGO_REGISTRY_TOKEN", False, "the upload reads CRATES_TOKEN, not a cargo registry token"),
    ("tar -xzf", False, "the .crate is not unpacked for re-packaging"),
]


def jobs_of(text):
    """(job -> its `if:` gates, job -> its raw block text)"""
    ifs, blocks, current = {}, {}, None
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
                blocks.setdefault(current, [])
                continue
            if current:
                blocks[current].append(line)
                m = re.match(r"^\s+if:\s*(.+?)\s*$", line)
                if m:
                    ifs[current].append(m.group(1))
    return ifs, {k: "\n".join(v) for k, v in blocks.items()}


def main():
    ifs, blocks = jobs_of(PATH.read_text())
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
    crates = blocks.get("crates", "")
    # forbidden needles are judged on code, not comments: the job's comments
    # explain why cargo publish / unpacking are not used
    crates_code = "\n".join(l for l in crates.splitlines()
                            if not l.strip().startswith("#"))
    if not crates:
        bad.append("crates: no `crates:` job")
    else:
        for needle, want, why in CRATES_SHAPE:
            hay = crates if want else crates_code
            if (needle in hay) != want:
                bad.append(
                    f"crates: {'missing' if want else 'forbidden'} "
                    f"`{needle}` ({why})")
    if bad:
        print("release.yml publishing gates:", file=sys.stderr)
        for b in bad:
            print(f"  {b}", file=sys.stderr)
        return 1
    print("release gates: publish, npm, pypi, rubygems and crates all require a push of a tag")
    print("release crates job: bin/crates-upload publishes the exact .crate bytes "
          "bound to SHA256SUMS (no cargo publish, no unpacking), token from "
          "crates-io-auth-action")
    return 0


if __name__ == "__main__":
    sys.exit(main())
