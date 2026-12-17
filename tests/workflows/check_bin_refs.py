#!/usr/bin/env python3
"""Fail when a workflow or a bin/ script calls a bin/<x> that does not exist.

Scope: .github/workflows/*.yml and bin/* (the executable surfaces).
Full-line comments are ignored (a comment may discuss a deleted script
as history); inline text is scanned. A reference is `bin/<name>` at the
start of a word, optionally prefixed by ./ or by $root/ or $here/ (the
repo-root variables bin/ scripts use). That excludes paths such as
$venv/bin/pip, $RUNNER_TEMP/.../bin/leanto and "$here/.lake/.../bin/leanto",
whose `bin/` is a directory inside some other tree, not this repo's bin/.

Exits 1 naming every missing reference as file:line. Runs in well under
a second with no build (test.yml, per CONTRIBUTING.md "CI").
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REF = re.compile(r"(?<![\w/.-])((?:\$(?:root|here)/|\./)?bin/([A-Za-z0-9][A-Za-z0-9._-]*))")


def scanned_files():
    yield from sorted((ROOT / ".github/workflows").glob("*.yml"))
    yield from sorted(p for p in (ROOT / "bin").iterdir() if p.is_file())


def main() -> int:
    existing = {p.name for p in (ROOT / "bin").iterdir() if p.is_file()}
    bad = []
    for path in scanned_files():
        rel = path.relative_to(ROOT)
        for lineno, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
            if line.lstrip().startswith("#"):
                continue
            for m in REF.finditer(line):
                name = m.group(2).rstrip("._-")
                if name not in existing:
                    bad.append(f"{rel}:{lineno}: calls bin/{name}, which does not exist")
    for b in bad:
        print(b)
    if bad:
        print(f"check_bin_refs: {len(bad)} missing bin/ reference(s)")
        return 1
    print("check_bin_refs: every bin/ reference in workflows and bin/ exists")
    return 0


if __name__ == "__main__":
    sys.exit(main())
