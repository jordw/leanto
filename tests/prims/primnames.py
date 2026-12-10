"""The primitives of Leanto/IR/Prim.lean, and the ways Lean code spells them.

Shared by tests/prims/check.py and tests/perf/check_costs.py (which imports it
by path), so both read the op set from the same place.

A primitive is one of:
  - a constructor of `Prim` with no arguments (`Prim.nat_add`, spelled `.nat_add`
    where the type is known; `.«&lam»` for the names Lean needs guillemets for);
  - a constructor of `FloatPrim` or `TmapPrim`, which `Prim.float` / `Prim.tmap`
    wrap (`Prim.float .add`, `.tmap .get`); its name is `float_add`, `tmap_get`;
  - a `uint<bits>_<op>` / `sint<bits>_<op>` family member: `Prim.uint bits op`
    carries the width and the operation as data, so it is not a constructor and
    is not listed here (tests/prims/check.py expands the families).
"""

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PRIM_LEAN = ROOT / "Leanto/IR/Prim.lean"

# the sub-inductives `Prim.float` / `Prim.tmap` wrap: (constructor, name prefix)
SUB_PREFIX = {"float": "float_", "tmap": "tmap_"}
# a constructor name at the start of a `|` segment (see _ctor_names)
CTOR_TOKEN_RE = re.compile(r"«[^»]+»|[A-Za-z_][\w?'·]*")
# the wrapper constructors of `Prim` taking the family as data: not fixed
# names (`Prim.float (op : FloatPrim)`, `Prim.uint bits op`); every other
# constructor of `Prim`, with or without arguments, is one
WRAPPER_CTORS = {"float", "tmap", "uint", "sint"}
# the constructor after `Prim.float` / `.float` (or `tmap`): `.add`, `.«x»`
SUB_CTOR = r"\.(?:«([^»]+)»|([A-Za-z_][\w?']*))"


def strip_comments(text: str) -> str:
    """`text` with Lean comments blanked out (newlines kept): `--` line
    comments and nested `/- ... -/` block comments (doc comments included),
    with string literals left alone. A constructor line may carry a trailing
    comment (`| foo -- the foo primitive`); without this, the reader does
    not see the primitive at all."""
    out: list[str] = []
    i, n = 0, len(text)

    def blank(ch: str) -> str:
        return "\n" if ch == "\n" else " "

    while i < n:
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    out.append("  ")
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append(blank(text[i]))
                    i += 1
        elif text[i] == '"':
            out.append(text[i])
            i += 1
            while i < n:
                out.append(text[i])
                c = text[i]
                i += 1
                if c == "\\" and i < n:
                    out.append(text[i])
                    i += 1
                elif c == '"':
                    break
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _body(text: str, header: str) -> str:
    """The text of an inductive after its header, up to its `deriving` line."""
    return text.split(header, 1)[1].split("deriving", 1)[0]


def _ctor_names(body: str) -> list[str]:
    """The constructor names an inductive body declares, in order.

    A constructor starts each `|` segment of a line, and there may be more
    than one segment on a line (`| nat_gcdx | zz_new_op`): splitting only on
    `|` at bracket depth 0 (so an argument type mentioning `|` does not
    start a spurious segment) and taking each segment's first token finds
    them all, arguments or not (`| zz_new_op (n : Nat)`). Continuation
    lines (arguments wrapped onto the next line) start no segment."""
    names: list[str] = []
    for line in body.splitlines():
        if not line.lstrip().startswith("|"):
            continue
        segments: list[str] = []
        depth = 0
        cur = ""
        for ch in line:
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            if ch == "|" and depth == 0:
                segments.append(cur)
                cur = ""
            else:
                cur += ch
        segments.append(cur)
        for seg in segments[1:]:
            m = CTOR_TOKEN_RE.match(seg.strip())
            if m:
                names.append(m.group(0).strip("«»"))
    return names


def _parsed_prim_names(text: str) -> set[str]:
    """`prim_names` by reading `Prim.lean` (the fallback when Lean itself
    cannot be asked, and the cross-check on what Lean prints)."""
    names: set[str] = set()
    for header, prefix in (("inductive FloatPrim where", "float_"),
                           ("inductive TmapPrim where", "tmap_"),
                           ("inductive Prim where", "")):
        for n in _ctor_names(_body(text, header)):
            if prefix == "" and n in WRAPPER_CTORS:
                continue
            names.add(prefix + n)
    return names


def _lean_prim_names(text: str) -> set[str] | None:
    """The names Lean itself gives `Prim.all`, or `None` when Lean is not
    available to ask (no `lean` on PATH) or `text` is not the real
    `Prim.lean` (the synthetic files of test_primnames.py).

    Compiles a copy of `Prim.lean` (from source, so an edited constructor
    line is seen whether or not the tree was rebuilt) plus a `#eval`
    printing each `Prim.all` entry's `Prim.name`, one per line. The result
    is cached under `.lake/prim-names/` keyed by the file's hash, so a lane
    pays the compile once. A failed compile is an error, not a fallback:
    silently reading the text again is how a new primitive went unseen."""
    if "def all : List Prim" not in text or "inductive Prim where" not in text:
        return None
    lean = os.environ.get("LEANTO_LEAN") or shutil.which("lean")
    if not lean:
        return None
    digest = hashlib.sha256(text.encode()).hexdigest()[:16]
    cache = ROOT / ".lake" / "prim-names" / f"{digest}.txt"
    if cache.exists():
        return set(cache.read_text().splitlines())
    with tempfile.TemporaryDirectory(prefix="leanto-prim-names.") as d:
        driver = Path(d) / "PrimNames.lean"
        driver.write_text(text + """

def primNamesMain : IO Unit := do
  for n in Leanto.IR.Prim.all.map Leanto.IR.Prim.name do
    IO.println n
#eval primNamesMain
""")
        r = subprocess.run([lean, str(driver)], capture_output=True, text=True, timeout=600)
    if r.returncode != 0:
        raise SystemExit("tests/prims/primnames.py: Lean cannot compile Leanto/IR/Prim.lean "
                         f"(exit {r.returncode}):\n{(r.stderr or r.stdout).strip()[-2000:]}")
    names = {ln.strip() for ln in r.stdout.splitlines() if ln.strip()}
    if not names:
        raise SystemExit("tests/prims/primnames.py: Lean printed no Prim.all names from Leanto/IR/Prim.lean")
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_text("\n".join(sorted(names)) + "\n")
    return names


def prim_names() -> set[str]:
    """Every fixed-name primitive, plus `float_<op>` and `tmap_<op>`, as the
    names `Prim.name` gives them: Lean's own `Prim.all` names when Lean can
    be asked, cross-checked against the names parsed from the source (a
    mismatch means the reader missed or invented a constructor, e.g. two
    constructors on one line or one taking arguments, and fails loudly
    rather than checking a smaller op set than the compiler has)."""
    raw = PRIM_LEAN.read_text()
    parsed = _parsed_prim_names(strip_comments(raw))
    # Lean gets the raw source: the comment-stripped text no longer satisfies
    # the file's own `#guard_msgs` expectations.
    lean_names = _lean_prim_names(raw)
    if lean_names is None:
        return parsed
    if parsed != lean_names:
        raise SystemExit("tests/prims/primnames.py: the primitive names parsed from Leanto/IR/Prim.lean "
                         f"differ from Lean's Prim.all names (parsed only: {sorted(parsed - lean_names)[:10]}, "
                         f"Lean only: {sorted(lean_names - parsed)[:10]}); teach the reader the new shape")
    return lean_names


def name_of(sub: str, op: str) -> str:
    """The primitive name of `Prim.<sub> .<op>` (`float`, `add`)."""
    return SUB_PREFIX[sub] + op


def ctor_uses(text: str, names: set[str]) -> set[str]:
    """The primitive names a Lean file spells as constructors: `.nat_add`,
    `.«&lam»`, `Prim.float .add`, `IR.Prim.tmap .get`, `(.float .add)`."""
    out: set[str] = set()
    for m in re.finditer(r"(?<![\w.])\.(«[^»]+»|[A-Za-z_][\w?·']*)", text):
        n = m.group(1).strip("«»")
        if n in names:
            out.add(n)
    sub = r"(?:(?<![\w.])(?:IR\.)?Prim\.|(?<![\w.])\.)(float|tmap)\s+\.([A-Za-z_][\w?']*)"
    for m in re.finditer(sub, text):
        n = name_of(m.group(1), m.group(2))
        if n in names:
            out.add(n)
    return out


def ctor_pattern(name: str) -> str:
    """A regex for how Lean spells the constructor of primitive `name`."""
    for sub, prefix in SUB_PREFIX.items():
        if name.startswith(prefix):
            return rf"(?:(?:IR\.)?Prim\.)?{sub}\s+\.{re.escape(name[len(prefix):])}(?![\w?'·])"
    q = re.escape(name)
    return rf"\.(?:«{q}»|{q})(?![\w?'·])"


def ctor_token(sub_g: str | None, name_g: str) -> str:
    """The primitive name of a constructor matched by `CTOR_TOKEN`."""
    name = name_g.strip("«»")
    return name_of(sub_g, name) if sub_g else name


# any constructor a match captures: `.add`, `.«&lam»`, `float .add` (with `Prim.`)
CTOR_TOKEN = (r"(?:(?:IR\.)?Prim\.)?(?:(float|tmap)\s+)?\.(«[^»]+»|[A-Za-z_][\w?·']*)")
