#!/usr/bin/env bash
# The runtime models (Leanto/Backend/<Language>/): nothing assumed, nothing stale.
#   1. no sorry, admit, axiom or native_decide in their code (comments aside)
#   2. every `/- source: <path>` block quotes a runtime that gen ships
#      (Leanto/Backend/<Language>/), and the text is still in it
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

bad = 0; quotes = 0
model_globs = ["Leanto/Backend/TypeScript/TS*.lean", "Leanto/Backend/TypeScript/HostTS.lean",
               "Leanto/Backend/Go/Go*.lean", "Leanto/Backend/Go/HostGo*.lean",
               "Leanto/Backend/Java/Java*.lean", "Leanto/Backend/Java/HostJava.lean",
               "Leanto/Backend/Python/Py*.lean", "Leanto/Backend/Dyn/*.lean", "Leanto/Backend/Ruby/R*b*.lean",
               "Leanto/Backend/Rust/*.lean", "Leanto/Backend/*.lean", "Leanto/Backend/Flow/*.lean", "Leanto/Backend/Check/*.lean"]
files = sorted({f for g in model_globs for f in pathlib.Path(".").glob(g)})
for f in files:
    text = f.read_text()
    for n, line in enumerate(strip_comments(text).split("\n"), 1):
        for w in re.findall(r"\b(sorry|admit|axiom|native_decide)\b", line):
            print(f"{f}:{n}: `{w}` is not allowed in a runtime model", file=sys.stderr); bad += 1
    for m in re.finditer(r"/- source: (\S+)\n(.*?)\n-/", text, re.S):
        quotes += 1
        src, quote = pathlib.Path(m.group(1)), m.group(2)
        line = text.count("\n", 0, m.start()) + 1
        if not str(src).startswith("Leanto/Backend/"):
            print(f"{f}:{line}: {src} is not a runtime gen ships (Leanto/Backend/<Language>/)", file=sys.stderr); bad += 1
        elif not src.is_file():
            print(f"{f}:{line}: source {src} does not exist", file=sys.stderr); bad += 1
        elif quote not in src.read_text():
            print(f"{f}:{line}: {src} no longer contains the quoted text: update the model and its proof", file=sys.stderr); bad += 1
if bad: sys.exit(1)
print(f"runtime models: {len(files)} file(s), no sorry/axiom; {quotes} quoted runtime source block(s) current")
PY
