#!/usr/bin/env python3
"""Tests for tests/links/check.py's anchor checking (run in lane build).

A link with a #fragment to a markdown file must name a heading anchor that
exists in that file, by GitHub's heading-slug rules (lowercase; punctuation
other than '-' and '_' removed; spaces to '-'; a repeated heading gets
'-1', '-2', ...). A bad anchor (`CONTRIBUTING.md#no-such-anchor`) is a
broken link just like a missing file.
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check  # noqa: E402

TARGET = """\
# Hello, World!

## The bar: `bin/test`

## Repeat

## Repeat
"""


class Anchors(unittest.TestCase):
    def setUp(self):
        self.dir = Path(tempfile.mkdtemp(prefix="leanto-link-test."))
        (self.dir / "other.md").write_text(TARGET)
        (self.dir / "code.py").write_text("# not markdown\n")

    def tearDown(self):
        for p in sorted(self.dir.rglob("*"), reverse=True):
            if p.is_file():
                p.unlink()
            else:
                p.rmdir()
        self.dir.rmdir()

    def broken(self, text):
        page = self.dir / "page.md"
        page.write_text(text + "\n")
        return check.check(page)

    def test_good_anchors(self):
        self.assertEqual([], self.broken("[x](other.md#hello-world)"))
        self.assertEqual([], self.broken("[x](other.md#the-bar-bintest)"))
        self.assertEqual([], self.broken("[x](other.md#repeat-1)"))
        self.assertEqual([], self.broken("[x](other.md)"))
        self.assertEqual([], self.broken("# Hello, World!\n\n[x](#hello-world)"))

    def test_bad_anchor_in_other_file(self):
        bad = self.broken("[x](other.md#no-such-anchor)")
        self.assertEqual(1, len(bad))
        self.assertIn("other.md#no-such-anchor", bad[0])

    def test_bad_anchor_in_same_file(self):
        bad = self.broken("# Title\n\n[x](#nope)")
        self.assertEqual(1, len(bad))

    def test_missing_file_still_reported(self):
        bad = self.broken("[x](gone.md#hello-world)")
        self.assertEqual(1, len(bad))

    def test_fragment_on_non_markdown_ignored(self):
        self.assertEqual([], self.broken("[x](code.py#anything)"))

    def test_explicit_html_anchor(self):
        page = self.dir / "page.md"
        page.write_text('- **Maps.** <a id="maps"></a> text\n\n[x](#maps)\n')
        self.assertEqual([], check.check(page))

    def test_percent_encoded_fragment(self):
        self.assertEqual([], self.broken("[x](other.md#the%2Dbar-bintest)"))


if __name__ == "__main__":
    unittest.main()
