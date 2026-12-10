#!/usr/bin/env python3
"""Broken relative links in tracked markdown.

Every [text](target) / ![alt](target) in a tracked *.md file whose target is
relative (no scheme, not an anchor) must name a file or directory that
exists, resolved against the markdown file's directory (the fragment is
dropped). Fenced code blocks and inline code spans are not links. Exit 1
listing each broken link as file:line: target.
"""
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parents[2]
LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*(?:<([^>\n]+)>|([^\s)]+))")
INLINE_CODE = re.compile(r"`[^`\n]*`")


def tracked_markdown():
    out = subprocess.run(
        ["git", "ls-files", "*.md"], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout
    return [ROOT / line for line in out.splitlines() if line.strip()]


def check(path):
    bad = []
    in_fence = False
    for lineno, line in enumerate(path.read_text(errors="ignore").splitlines(), 1):
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        text = INLINE_CODE.sub("", line)
        for m in LINK_RE.finditer(text):
            target = (m.group(1) or m.group(2) or "").strip()
            if not target or target.startswith("#"):
                continue
            parsed = urlparse(target)
            if parsed.scheme or parsed.netloc:
                continue
            rel = unquote(parsed.path)
            if not rel:
                continue
            if not (path.parent / rel).exists():
                bad.append(f"{path.relative_to(ROOT)}:{lineno}: {target}")
    return bad


def main():
    broken = []
    files = tracked_markdown()
    for path in files:
        broken += check(path)
    if broken:
        print("broken relative links in tracked markdown:", file=sys.stderr)
        for b in broken:
            print(f"  {b}", file=sys.stderr)
        return 1
    print(f"links: {len(files)} tracked markdown files, no broken relative links")
    return 0


if __name__ == "__main__":
    sys.exit(main())
