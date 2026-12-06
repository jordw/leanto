"""`bin/test --perf`'s memory case (v0.4 plan item 13; TS audit #5): a host
keeps version 0 of a 10-key map and applies 400,000 updates to the newest.
Map versions are undo notes on the newest (docs/design.md §3.4); the runtimes
cut the line every 2n + 16 updates, so the kept version costs O(n), not
O(later updates). Before the cut it grew by tens of MB (TS: +36 MB per
100,000 updates).

Reads `<dir>/versions-<lang>.tsv` (`updates<TAB>bytes live`, written by
tests/rb/versions.rb, tests/py/versions.py, tests/java/Versions.java and
tests/go/versions) and fails if the live memory grew with the updates: more
than LIMIT bytes over the start, or more from 100,000 to 400,000 updates
than from 0 to 100,000 (with LIMIT's slack: Java's heap figure moves by a
few hundred KB from one GC to the next)."""

import sys
from pathlib import Path

LANGS = {"rb": "Ruby", "py": "Python", "java": "Java", "go": "Go"}
LIMIT = 4_000_000


def main() -> None:
    out = Path(sys.argv[1])
    bad = False
    print("| Language | live at 0 | +100k updates | +400k updates |")
    print("|---|---|---|---|")
    for lang, name in LANGS.items():
        rows = dict(tuple(map(int, line.split("\t"))) for line in (out / f"versions-{lang}.tsv").read_text().split("\n") if line)
        b0, b1, b4 = rows[0], rows[100_000], rows[400_000]
        print(f"| {name} | {b0 / 1e6:.1f} MB | {(b1 - b0) / 1e6:+.2f} MB | {(b4 - b0) / 1e6:+.2f} MB |")
        if b4 - b0 > LIMIT or (b4 - b1) > (b1 - b0) + LIMIT // 4:
            print(f"versions: {name}: a kept map version grew with the updates", file=sys.stderr)
            bad = True
    sys.exit(1 if bad else 0)


main()
