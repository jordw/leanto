#!/usr/bin/env bash
# The runtime models (Leanto/Backend/<Language>/): nothing assumed. No sorry,
# admit, axiom or native_decide in their code (comments aside).
# Run from the repository root (the build lane, after lake build compiled the
# proofs: compilation is what checks them).
set -euo pipefail
cd "$(dirname "$0")/../.."
# the dev image has `python` (3.12), a Mac `python3`
py="$(command -v python3 || command -v python)"
"$py" - <<'PY'
import pathlib, re, sys

def strip_comments(s):
    # Lean block comments nest; line comments run to the end of the line
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i): depth += 1; i += 2; continue
        if depth and s.startswith("-/", i): depth -= 1; i += 2; continue
        if depth: out.append("\n" if s[i] == "\n" else " "); i += 1; continue
        if s.startswith("--", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':  # a string literal is code, not a comment opener
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1]); i = j + 1; continue
        out.append(s[i]); i += 1
    return "".join(out)

bad = 0
model_globs = ["Leanto/Backend/TypeScript/TS*.lean",
               "Leanto/Backend/Go/Go*.lean", "Leanto/Backend/Go/HostGo*.lean",
               "Leanto/Backend/Java/Java*.lean", "Leanto/Backend/Java/HostJava.lean",
               "Leanto/Backend/Python/Py*.lean", "Leanto/Backend/Dyn/*.lean", "Leanto/Backend/Ruby/R*b*.lean",
               "Leanto/Backend/Rust/*.lean", "Leanto/Backend/*.lean", "Leanto/Backend/Flow/*.lean", "Leanto/Backend/Typed/*.lean", "Leanto/Backend/Check/*.lean"]
files = sorted({f for g in model_globs for f in pathlib.Path(".").glob(g)})
for f in files:
    text = f.read_text()
    for n, line in enumerate(strip_comments(text).split("\n"), 1):
        for w in re.findall(r"\b(sorry|admit|axiom|native_decide)\b", line):
            print(f"{f}:{n}: `{w}` is not allowed in a runtime model", file=sys.stderr); bad += 1
if bad: sys.exit(1)
print(f"runtime models: {len(files)} file(s), no sorry/axiom")
PY
