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

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PRIM_LEAN = ROOT / "Leanto/IR/Prim.lean"

# the sub-inductives `Prim.float` / `Prim.tmap` wrap: (constructor, name prefix)
SUB_PREFIX = {"float": "float_", "tmap": "tmap_"}
# a constructor line of an inductive: `  | name` with no arguments
CTOR_LINE = re.compile(r"^  \| («[^»]+»|[A-Za-z_]\w*)\s*$", re.M)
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


def prim_names() -> set[str]:
    """Every fixed-name primitive, plus `float_<op>` and `tmap_<op>`, as the
    names `Prim.name` gives them."""
    text = strip_comments(PRIM_LEAN.read_text())
    names: set[str] = set()
    for header, prefix in (("inductive FloatPrim where", "float_"),
                           ("inductive TmapPrim where", "tmap_"),
                           ("inductive Prim where", "")):
        for m in CTOR_LINE.finditer(_body(text, header)):
            names.add(prefix + m.group(1).strip("«»"))
    return names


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
