"""The contract names no check the generated code does not run.

    python3 tests/contract/drift.py <contract.json> <trees>

<contract.json> is `leanto contract Fixtures.Contract --proofs ...`; <trees>/<lang> is
`leanto gen Fixtures.Contract --to <lang> ...`. For every public function and
language, the parameters whose entry point range-checks a Nat53/Int53 (read
from the generated code) must be exactly the parameters the contract lists as
checked at the call in that language (Leanto/Contract.lean, `entryChecks`).
Removing the refinement (`leasePlain`, a Nat where `lease` has a Nat53) removes
the check from both. Exit 1, with the differences, if they disagree."""
import json, os, re, sys

LANGS = ["ts", "rb", "py", "java", "go", "rs"]
EXT = {"ts": ".ts", "rb": ".rb", "py": ".py", "java": ".java", "go": ".go", "rs": ".rs"}


def source(tree):
    out = []
    for dp, _, fs in sorted(os.walk(tree)):
        for f in sorted(fs):
            if any(f.endswith(e) for e in EXT.values()) and "runtime" not in dp and "/rt" not in dp:
                out.append(open(os.path.join(dp, f), encoding="utf-8").read())
    return "\n".join(out)


def region(lines, name):
    """The lines of the public entry point whose doc names Lean's `name`: from
    its doc to the next function's doc (the first such doc is the public one;
    Ruby's second, in LeanImpl, has no checks and is skipped by the caller)."""
    tag = "`%s`" % name
    starts = [i for i, l in enumerate(lines) if tag in l and ("Lean: " in l or "Lean's " in l)]
    res = []
    for i in starts:
        j = i + 1
        while j < len(lines) and not re.search(r"Lean: `|Lean's `", lines[j]):
            j += 1
        res.append(lines[i:j])
    return res


def checked_params(lang, text, name):
    lines = text.split("\n")
    found = set()
    for reg in region(lines, name):
        body = "\n".join(reg)
        if lang == "ts":
            pat = r"rt\.ckN53\((\w+)"
        elif lang == "rb":
            pat = r"(?:n53|i53)!\((\w+)"
        elif lang == "java":
            pat = r"Rt\.in53\((\w+)"
        elif lang == "go":
            pat = r"rt\.Check[NI]53\((\w+)"
        elif lang == "py":
            consts = {m.group(1) for m in re.finditer(r"^(_ck\d+) = rt\.ck_[ni]53$", text, re.M)}
            found |= {m.group(2).lstrip("_") for m in re.finditer(r"(_ck\d+)\((\w+)\)", body) if m.group(1) in consts}
            continue
        else:
            return found  # Rust: its entry points have no checks to find
        found |= {m.group(1).lstrip("_") for m in re.finditer(pat, body)}
    return found


def main():
    contract = json.load(open(sys.argv[1]))
    trees = sys.argv[2]
    bad = []
    for lang in LANGS:
        text = source(os.path.join(trees, lang))
        for fn in contract["functions"]:
            want = {c["param"].lstrip("_") for c in fn["checkedAtCall"] if lang in c["languages"]}
            got = checked_params(lang, text, fn["function"])
            if want != got:
                bad.append("%s %s: the contract lists %s, the generated entry point checks %s"
                           % (lang, fn["function"], sorted(want), sorted(got)))
    if bad:
        print("\n".join(bad), file=sys.stderr)
        return 1
    n = sum(len(f["checkedAtCall"]) for f in contract["functions"])
    print("the contract and the generated entry points agree (%d listed checks, %d languages)" % (n, len(LANGS)))
    return 0


sys.exit(main())
