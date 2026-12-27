#!/usr/bin/env python3
"""Every file that a Lean module includes is one that Lake knows of.

Lake doesn't see what `include_str` reads: without `needs` (lakefile.toml), a build after a change to a runtime alone keeps the old one,
beside a new printer. So only the modules of LeantoFiles include files, and each file is in one of the input directories they need.
Usage: check_included_files.py   (from the repository's root; needs no build)
"""
import re
import sys
import tomllib
from pathlib import Path

config = tomllib.loads(Path("lakefile.toml").read_text())
library = next(lib for lib in config["lean_lib"] if lib["name"] == "LeantoFiles")
inputs = [d for d in config["input_dir"] if d["name"] in library["needs"]]
bad: list[str] = []
count = 0


def known(path: Path) -> bool:
    for d in inputs:
        if path.is_relative_to(d["path"]):
            extensions = d.get("filter", {}).get("extension")
            if extensions is None or path.suffix[1:] in extensions:
                return True
    return False


for source in [Path("Main.lean"), *Path("Leanto").rglob("*.lean"), *Path("LeantoFiles").rglob("*.lean")]:
    for included in re.findall(r'include_(?:str|bytes)\s+"([^"]*)"', source.read_text()):
        count += 1
        path = Path(*(source.parent / included).parts)
        path = Path(path.resolve().relative_to(Path.cwd().resolve()))
        if source.parts[0] != "LeantoFiles":
            bad.append(f"{source}: includes {path}: only the modules of LeantoFiles may include a file")
        elif not known(path):
            bad.append(f"{source}: {path} is in none of the input directories that LeantoFiles needs (lakefile.toml)")
if count == 0:
    bad.append("no included file was found: this check no longer sees them")
print("\n".join(bad) or f"{count} included files, all known to Lake")
sys.exit(1 if bad else 0)
