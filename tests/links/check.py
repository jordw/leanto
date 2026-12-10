#!/usr/bin/env python3
"""Broken relative links in tracked markdown.

Every [text](target) / ![alt](target) in a tracked *.md file whose target is
relative (no scheme) must name a file or directory that exists, resolved
against the markdown file's directory. A #fragment aimed at a markdown
file (or at the same file, or at a directory's README) must also name a
heading anchor that exists there, by GitHub's slug rules. Fenced code
blocks and inline code spans are not links. Exit 1 listing each broken
link as file:line: target.
"""
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parents[2]
LINK_RE = re.compile(r"!?\[[^\]]*\]\(\s*(?:<([^>\n]+)>|([^\s)]+))")
INLINE_CODE = re.compile(r"`[^`\n]*`")


def slugify(heading):
    """GitHub's heading anchor for one heading's text."""
    text = heading.strip()
    # the heading's rendered text: links/images keep their text, code ticks,
    # emphasis markers and HTML tags go away
    text = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"<[^>]+>", "", text)
    text = text.replace("`", "")
    text = text.lower()
    # drop punctuation (anything but word chars, hyphens and spaces), then
    # spaces become hyphens
    text = re.sub(r"[^\w\- ]", "", text, flags=re.UNICODE)
    return text.replace(" ", "-")


_anchor_cache = {}


def anchors_of(path):
    """The anchors GitHub gives the headings of a markdown file."""
    path = Path(path)
    key = str(path)
    if key in _anchor_cache:
        return _anchor_cache[key]
    found = set()
    counts = {}

    def add(heading):
        base = slugify(heading)
        slug = base
        n = counts.get(base, 0)
        while slug in found:
            n += 1
            slug = f"{base}-{n}"
        counts[base] = n
        found.add(slug)

    in_fence = False
    prev = ""
    try:
        lines = path.read_text(errors="ignore").splitlines()
    except OSError:
        lines = []
    for line in lines:
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            prev = ""
            continue
        if in_fence:
            continue
        # explicit anchors a file may carry instead of a heading
        # (<a id="maps"></a>): GitHub links to those too
        for am in re.finditer(r"(?:id|name)\s*=\s*[\"']([^\"']+)[\"']", line):
            found.add(am.group(1))
        m = re.match(r"#{1,6}\s+(.*?)(?:\s+#+)?\s*$", line)
        if m:
            add(m.group(1))
        elif re.match(r"(?:=+|-+)\s*$", line) and prev.strip() and not prev.lstrip().startswith(("#", "-", "*", ">", "|")):
            add(prev)  # a setext heading
        prev = line
    _anchor_cache[key] = found
    return found


def display(path):
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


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
            if not target:
                continue
            parsed = urlparse(target)
            if parsed.scheme or parsed.netloc:
                continue
            rel = unquote(parsed.path)
            frag = unquote(parsed.fragment)
            if not rel:
                # a bare #anchor: it must name a heading of this file
                if frag and frag not in anchors_of(path):
                    bad.append(f"{display(path)}:{lineno}: {target}")
                continue
            dest = path.parent / rel
            if not dest.exists():
                bad.append(f"{display(path)}:{lineno}: {target}")
                continue
            if not frag:
                continue
            md = None
            if dest.is_file() and dest.suffix.lower() == ".md":
                md = dest
            elif dest.is_dir():
                for name in ("README.md", "readme.md"):
                    if (dest / name).is_file():
                        md = dest / name
                        break
            if md is not None and frag not in anchors_of(md):
                bad.append(f"{display(path)}:{lineno}: {target}")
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
