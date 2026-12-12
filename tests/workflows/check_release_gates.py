#!/usr/bin/env python3
"""release.yml: nothing is published before every check has passed.

workflow_dispatch on a tag ref must only build tarballs (the workflow header
promises as much), so every job that publishes or releases (publish, npm,
pypi, rubygems, crates) must be gated on `github.event_name == 'push'` as well as the tag ref;
pypi, rubygems and crates keep their *_TRUSTED_PUBLISHING variable gates.

The order is a shape too. `assemble` writes SHA256SUMS over the release's
files; `preflight` checks those exact bytes (every check that can fail: the
checksums, bin/crates-upload --dry-run, npm publish --dry-run of the tarball,
the Maven build of runtime/java as JitPack builds it, and the PyPI and
RubyGems checks their jobs run before uploading); `publish` needs `preflight`
and releases the `release-dist` artifact; the registry jobs need `publish`.
Nothing before `publish` may upload, release or publish. Exit 1 naming each
violation.

The crates job also has a shape, not just a gate: it must publish the
release's exact .crate bytes through bin/crates-upload (bound to the
released SHA256SUMS, --dry-run validated first, token from
crates-io-auth-action) - never `cargo publish` on an unpacked folder,
which re-packs the crate into different bytes (bin/crates-upload's
docstring; proposals/crates-package.md).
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
    "npm": [],
    "pypi": ["vars.PYPI_TRUSTED_PUBLISHING"],
    "rubygems": ["vars.RUBYGEMS_TRUSTED_PUBLISHING"],
    "crates": ["vars.CRATES_TRUSTED_PUBLISHING"],
}
# what each job waits for: the chain that makes publishing follow the checks
NEEDS = {
    "assemble": ["linux", "macos"],
    "preflight": ["assemble"],
    "publish": ["preflight"],
    "npm": ["publish"],
    "pypi": ["publish"],
    "rubygems": ["publish"],
    "crates": ["publish"],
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
    ("bin/crates-upload", "validates the crate's upload body"),
    ("npm publish --dry-run", "npm accepts the exact tarball"),
    ("-f runtime/java/pom.xml package", "the Java runtime builds as JitPack builds it"),
    ("openjdk-21", "JitPack's JDK (jitpack.yml)"),
    ("3.6.3", "the Maven version floor"),
    ("twine check", "the PyPI files pass twine check"),
    ("gem install --local", "the gem installs from its file"),
]
# what publish must contain (code lines): the checked set, released as it is
PUBLISH_SHAPE = [
    ("release-dist", "releases the artifact preflight checked"),
    ("sha256sum -c SHA256SUMS", "checks the files are the ones SHA256SUMS names"),
]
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
        # a dry run is the only npm publish and crates upload allowed before publish
        for line in code(blocks.get(job, "")).splitlines():
            if "npm publish" in line and "--dry-run" not in line:
                bad.append(f"{job}: `npm publish` without --dry-run before publish: {line.strip()}")
            if "crates-upload" in line and "--dry-run" not in line and "sha256sums" not in line:
                bad.append(f"{job}: `crates-upload` without --dry-run before publish: {line.strip()}")
    pre = code(blocks.get("preflight", ""))
    for needle, why in PREFLIGHT_SHAPE:
        if needle not in pre:
            bad.append(f"preflight: missing `{needle}` ({why})")
    for gate in ("vars.PYPI_TRUSTED_PUBLISHING", "vars.RUBYGEMS_TRUSTED_PUBLISHING"):
        if not any(gate in g for g in ifs.get("preflight", [])):
            bad.append(f"preflight: its {gate} check is not gated on the registry being enabled")
    pub = code(blocks.get("publish", ""))
    for needle, why in PUBLISH_SHAPE:
        if needle not in pub:
            bad.append(f"publish: missing `{needle}` ({why})")
    crates = blocks.get("crates", "")
    # forbidden needles are judged on code, not comments: the job's comments
    # explain why cargo publish / unpacking are not used
    crates_code = code(crates)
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
    print("release order: assemble -> preflight (every check that can fail, no upload) -> publish -> registries")
    print("release crates job: bin/crates-upload publishes the exact .crate bytes "
          "bound to SHA256SUMS (no cargo publish, no unpacking), token from "
          "crates-io-auth-action")
    return 0


if __name__ == "__main__":
    sys.exit(main())
