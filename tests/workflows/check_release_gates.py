#!/usr/bin/env python3
"""release.yml: nothing is published before every check has passed.

workflow_dispatch on a tag ref must only build tarballs (the workflow header
promises as much), so every job that publishes or releases must be gated on
`github.event_name == 'push'` as well as the tag ref.

The order is a shape too. `assemble` writes SHA256SUMS over the release's
files; `preflight` checks those exact bytes; `publish` needs `preflight` and
releases the `release-dist` artifact. Nothing before `publish` may upload or
release. Exit 1 naming each violation. (0.8 ships no runtime packages:
generated code carries its runtime.)
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PATH = ROOT / ".github/workflows/release.yml"
PUSH_TAG = ["github.event_name == 'push'", "github.ref_type == 'tag'"]
JOBS = {
    "assemble": [],
    "preflight": [],
    "publish": [],
}
# what each job waits for: the chain that makes publishing follow the checks
NEEDS = {
    "assemble": ["linux", "macos"],
    "preflight": ["assemble"],
    "publish": ["preflight"],
}
# jobs before publish: nothing in them may release or upload (code lines only)
BEFORE_PUBLISH = ["assemble", "preflight"]
UPLOAD_NEEDLES = [
    ("gh release create", "creates the GitHub release"),
    ("gem push", "pushes a gem"),
    ("twine upload", "uploads to PyPI"),
    ("gh-action-pypi-publish", "uploads to PyPI"),
    ("cargo publish", "uploads to crates.io"),
    ("rust-lang/crates-io-auth-action", "mints a registry token"),
    ("git push", "pushes a tag"),
]
# what preflight must contain (code lines), as (needle, why)
PREFLIGHT_SHAPE = [
    ("sha256sum -c SHA256SUMS", "checks the files against SHA256SUMS"),
]
# what publish must contain (code lines): the checked set, released as it is
PUBLISH_SHAPE = [
    ("release-dist", "releases the artifact preflight checked"),
    ("sha256sum -c SHA256SUMS", "checks the files are the ones SHA256SUMS names"),
]

# assemble and publish refuse a tag whose commit has no passing run of this
# workflow file on a push (code lines)
VERIFY_GATE = "actions/workflows/verify.yml/runs?head_sha="
VERIFY_GATED = ["assemble", "publish"]


def jobs_of(text):
    """(job -> its `if:` lines, job -> its raw block text)"""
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


def code(block):
    """the block's lines that are not comments: needles are judged on code"""
    return "\n".join(l for l in block.splitlines() if not l.strip().startswith("#"))


def needs_of(block):
    """the jobs a job's `needs:` names"""
    for line in block.splitlines():
        m = re.match(r"^    needs:\s*\[(.*)\]\s*$", line)
        if m:
            return [n.strip() for n in m.group(1).split(",") if n.strip()]
    return []


def main():
    ifs, blocks = jobs_of(PATH.read_text())
    bad = []
    for job, extra in JOBS.items():
        gates = ifs.get(job, [])
        want = [*PUSH_TAG, *extra]
        if job not in blocks:
            bad.append(f"{job}: no such job")
            continue
        if not gates:
            bad.append(f"{job}: no `if:` gate")
            continue
        for w in want:
            if not any(w in g for g in gates):
                bad.append(f"{job}: gate {gates} is missing `{w}`")
    for job, want in NEEDS.items():
        have = needs_of(blocks.get(job, ""))
        for w in want:
            if w not in have:
                bad.append(f"{job}: needs {have} but must need `{w}`")
    for job in BEFORE_PUBLISH:
        for needle, why in UPLOAD_NEEDLES:
            if needle in code(blocks.get(job, "")):
                bad.append(f"{job}: `{needle}` before publish ({why})")
    for job in VERIFY_GATED:
        if VERIFY_GATE not in code(blocks.get(job, "")):
            bad.append(f"{job}: does not ask for a passing verify.yml run on the tagged commit")
    pre = code(blocks.get("preflight", ""))
    for needle, why in PREFLIGHT_SHAPE:
        if needle not in pre:
            bad.append(f"preflight: missing `{needle}` ({why})")
    pub = code(blocks.get("publish", ""))
    for needle, why in PUBLISH_SHAPE:
        if needle not in pub:
            bad.append(f"publish: missing `{needle}` ({why})")
    if bad:
        print("release.yml publishing gates:", file=sys.stderr)
        for b in bad:
            print(f"  {b}", file=sys.stderr)
        return 1
    print("release gates: assemble, preflight and publish require a push of a tag")
    print("release order: assemble -> preflight (every check that can fail, no upload) -> publish")
    return 0


if __name__ == "__main__":
    sys.exit(main())
