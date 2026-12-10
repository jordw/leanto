"""The Rust runtime crate is leanto-runtime (lib leanto_runtime).

Renamed from leanto-rt / leanto_rt to match the npm, PyPI and gem names;
nothing is published to crates.io (the name there is claimed by a
placeholder). This is a RUST check: leanto_rt remains the Python import
name, so Python occurrences are not flagged (and the last checks below
assert Python's name is still there).

Asserts:
  - runtime/rs/Cargo.toml package name is leanto-runtime and lib name
    is leanto_runtime;
  - the generator names that crate, so generated Cargo.toml files
    and use lines name leanto-runtime / leanto_runtime, never the old
    pair (host code still sees the rt alias);
  - no generated Rust tree present names the old crate;
  - docs that name the Rust crate installation name leanto-runtime;
  - Python still names its runtime leanto_rt.
Exits 1 with one line per problem.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
problems = []


def read(rel):
    p = ROOT / rel
    if not p.exists():
        problems.append(f"{rel}: missing")
        return ""
    return p.read_text(errors="replace")


def check_no_old(rel, text=None):
    text = read(rel) if text is None else text
    for pat in ("leanto-rt", "leanto_rt::", "pub use leanto_rt"):
        if pat in text:
            problems.append(f"{rel}: names the old Rust crate ({pat!r})")


# runtime/rs/Cargo.toml: package and lib names
cargo = read("runtime/rs/Cargo.toml")
if 'name = "leanto-runtime"' not in cargo:
    problems.append('runtime/rs/Cargo.toml: package name is not "leanto-runtime"')
if 'name = "leanto_runtime"' not in cargo:
    problems.append('runtime/rs/Cargo.toml: lib name is not "leanto_runtime"')

# generator wiring
host = read("Leanto/Host.lean")
if 'rsRuntimeCrate : String := "leanto-runtime"' not in host:
    problems.append('Leanto/Host.lean: rsRuntimeCrate is not "leanto-runtime"')
runtime = read("Leanto/Backend/Runtime.lean")
if "pub use leanto_runtime as rt;" not in runtime:
    problems.append("Leanto/Backend/Runtime.lean: no `pub use leanto_runtime as rt;`")
check_no_old("Leanto/Backend/Runtime.lean", runtime)
# Runtime.lean also carries Python's leanto_rt; only the hyphenated Rust
# crate name and the Rust `pub use leanto_rt` / `leanto_rt::` forms are
# forbidden there, which check_no_old above covers.

# Files that must not name the old Rust crate at all (Rust contexts only;
# Python lines in mixed files use leanto_rt. with a dot, never ::).
NO_OLD = [
    "runtime/rs/rt.rs",
    "Leanto/Host.lean",
    "Leanto/Lang/Rust.lean",
    "bin/verify-release",
    "tests/lanes/build.sh",
    "tests/runtimes/fetch.sh",
    "tests/runtimes/run.sh",
    "tests/runtimes/rs/Cargo.toml",
    "tests/runtimes/rs/Cargo.lock.in",
    "tests/runtimes/rs/src/main.rs",
    "audit/rs/REPORT.md",
    "README.md",
    "docs/guide.md",
    "docs/design.md",
    "docs/releasing.md",
]
for rel in NO_OLD:
    if rel in ("README.md", "docs/guide.md", "docs/design.md", "docs/releasing.md"):
        check_no_old(rel, read(rel).replace("leanto_rt.py", "").replace("import leanto_rt", ""))
    else:
        check_no_old(rel)

# docs name the Rust crate leanto-runtime
for rel in ("README.md", "docs/guide.md", "docs/design.md", "docs/releasing.md"):
    if "leanto-runtime" not in read(rel):
        problems.append(f"{rel}: does not name the Rust crate leanto-runtime")

# proposals/pypi-package.md records a dated PyPI name check; it must no
# longer claim the Rust crate is called leanto-rt.
proposal = read("proposals/pypi-package.md")
if "matches the Rust crate `leanto-rt`" in proposal:
    problems.append("proposals/pypi-package.md: still says the Rust crate is leanto-rt")

# generated Rust trees, when present (the build lane writes them just before
# this step; they are not committed): Cargo.toml files and .rs sources.
# apps/*/gen/rs are NOT scanned: the apps lane writes them after this step,
# so on a machine that has run an older version they are stale leftovers, not
# the generator's current output (tests/rs/gen covers the same rt.rs text).
gen_roots = [ROOT / "tests/rs/gen", ROOT / "tests/rs/apigen"]
for root in gen_roots:
    if not root.exists():
        continue
    for p in sorted(root.rglob("*")):
        if not p.is_file() or "target" in p.parts:
            continue
        if p.name != "Cargo.toml" and p.suffix != ".rs":
            continue
        text = p.read_text(errors="replace")
        rel = str(p.relative_to(ROOT))
        if "leanto-rt" in text or "leanto_rt" in text:
            problems.append(f"{rel}: generated Rust names leanto-rt / leanto_rt")

# Python is untouched: its import name stays leanto_rt.
if not (ROOT / "runtime/py/leanto_rt/__init__.py").exists():
    problems.append("runtime/py/leanto_rt/__init__.py: missing (Python name changed?)")
if 'packages = ["leanto_rt"]' not in read("runtime/py/pyproject.toml"):
    problems.append('runtime/py/pyproject.toml: does not name the leanto_rt package')
if "leanto_rt" not in read("Leanto/Backend/Python.lean"):
    problems.append("Leanto/Backend/Python.lean: no longer names leanto_rt")

if problems:
    for problem in problems:
        print(f"rust-crate-name: {problem}")
    sys.exit(1)
print("rust-crate-name: Rust runtime crate is leanto-runtime (lib leanto_runtime); Python leanto_rt unchanged")
