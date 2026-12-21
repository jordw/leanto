#!/usr/bin/env python3
"""verify.yml runs every lane bin/test runs, and no other.

The lane list is the LANES of verify.yml's plan job. bin/test's lanes are
`bin/keys lanes` (less build, which the build job runs), and each is a file
tests/lanes/<lane>.sh. A new lane that is not added to verify.yml would pass
CI without ever being run there; this fails naming it. Exit 1 on a difference.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
text = (ROOT / ".github/workflows/verify.yml").read_text()
m = re.search(r"^\s+LANES: ([a-z0-9 ]+)$", text, re.M)
if not m:
    sys.exit("verify.yml: no LANES list in the plan job")
verify = set(m.group(1).split())
test = set(subprocess.run([str(ROOT / "bin/keys"), "lanes"], capture_output=True, text=True, check=True).stdout.split()) - {"build"}
files = {p.stem for p in (ROOT / "tests/lanes").glob("*.sh")} - {"lib", "run", "build"}
bad = []
for what, lanes in (("bin/test's lanes (bin/keys lanes)", test), ("tests/lanes/*.sh", files)):
    for l in sorted(lanes - verify):
        bad.append(f"{l}: in {what} but not in verify.yml's LANES")
    for l in sorted(verify - lanes):
        bad.append(f"{l}: in verify.yml's LANES but not in {what}")
if bad:
    print("verify.yml's lanes differ from bin/test's:", file=sys.stderr)
    for b in bad:
        print(f"  {b}", file=sys.stderr)
    sys.exit(1)
print(f"verify.yml runs bin/test's {len(verify)} lanes")
