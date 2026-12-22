"""The runtime functions that the proofs are about are the runtimes' own.

A proof about a runtime function is about a copy of it in Lean, under the text it was copied from
(`/- source: <file>`). Each text must still be in its file; if one isn't, update the copy and its proof.
Run from the repository root.
"""
import pathlib, re, sys

quotes = bad = 0
for f in sorted(pathlib.Path("Leanto").rglob("*.lean")):
    text = f.read_text(encoding="utf-8")
    for m in re.finditer(r"/- source: (\S+)\n(.*?)\n-/", text, re.S):
        quotes += 1
        src = pathlib.Path(m[1])
        if not src.is_file() or m[2] not in src.read_text(encoding="utf-8"):
            bad += 1
            print(f"{f}:{text.count(chr(10), 0, m.start()) + 1}: {src} does not have this text", file=sys.stderr)
print(f"quotes: {quotes} quoted runtime functions, {bad} not in the runtime")
sys.exit(1 if bad or quotes < 71 else 0)
